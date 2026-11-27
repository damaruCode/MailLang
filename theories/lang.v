From iris.program_logic Require Export language ectx_language ectxi_language.
From stdpp Require Export binders strings.
From stdpp Require Import gmap.
From iris.algebra Require Export ofe.
From iris.prelude Require Import options.

(** * MailLang: syntax and operational semantics.

    Mechanization of the core language of the thesis (chapters Syntax
    and Operational Semantics), structured analogously to HeapLang.
    Design points, following the LaTeX development:

    - The expressions of the Iris language are *processes* (i, e): a
      pid paired with a MailLang expression.  Evaluation contexts act
      on the expression component only, and the pid never changes.
      This gives every expression its "self": [TryRec] reads the
      mailbox of the executing process.
    - Functions are recursive closures of arity 0 or 1
      ([fun f() -> e end] applied with [e()], and [fun f(X) -> e end]
      applied with [e1(e2)]); applying a closure at the wrong arity is
      stuck.  Self-names and parameters are [binder]s (as in HeapLang),
      so anonymous functions are closures with an anonymous self-name,
      and [let] is a derived form: a beta redex
      [Let x e1 e2 := App (Val (FunV BAnon x e2)) e1].
    - Values are atoms, pids, pairs {v1, v2}, and closures; every value
      is a message (anything can be sent, as in Erlang).  [TryRec]
      returns the Erlang-style {ok, μ} for a received message μ and the
      atom none for a failed attempt: the success is a pair, the
      failure an atom, so the outcomes are distinguished by shape and
      no atom is reserved (a received atom none arrives as {ok, none}).
    - Patterns are nested: atoms, variables, and pair patterns
      {p1, p2}.  Patterns are LINEAR by convention (a repeated variable
      is not Erlang's equality check; see Assumptions.md).
    - [Spawn e] evaluates its argument in the parent to a nullary
      closure v, as Erlang's spawn/1 does; the new process runs the
      application [v()].  [spawn(v)] with anything but a nullary
      closure is stuck at the caller.
    - [TryRec] is total on allocated pids and atomic; the blocking
      receive [Recv] is a derived nullary busy-wait loop. *)

Definition pid := positive.
Definition atom := string.

(** Patterns: an atom matches exactly that atom; a variable matches
    any value and (in [Case]) binds it; a pair pattern matches a pair
    componentwise.  Patterns are linear by convention. *)
Inductive pat : Set :=
  | PatAtom (a : atom)
  | PatVar (X : string)
  | PatPair (p1 p2 : pat).

(** Whether a pattern binds the variable x (used by substitution to
    stop below a binding clause). *)
Fixpoint pat_binds (p : pat) (x : string) : bool :=
  match p with
  | PatAtom _ => false
  | PatVar X => bool_decide (X = x)
  | PatPair p1 p2 => pat_binds p1 x || pat_binds p2 x
  end.

Inductive expr :=
  | Val (v : val)
  | Var (X : string)
  | App0 (e : expr)                       (* e() *)
  | App (e1 e2 : expr)                    (* e1(e2) *)
  | Pair (e1 e2 : expr)                   (* {e1, e2} *)
  | Spawn (e : expr)                      (* e evaluates to a nullary closure *)
  | Send (e1 e2 : expr)                   (* e1 ! e2 *)
  | TryRec (ps : list pat)                (* one receive attempt, own mailbox *)
  | Case (e : expr) (brs : list (pat * expr))
with val :=
  | AtomV (a : atom)
  | PidV (p : pid)
  | PairV (v1 v2 : val)                   (* {v1, v2} *)
  | FunV0 (f : binder) (e : expr)         (* fun f() -> e end *)
  | FunV (f x : binder) (e : expr).       (* fun f(X) -> e end *)

(** Derived forms: anonymous functions and [let] as a beta redex.
    These are notations, not definitions, so that the proof mode's
    syntactic analysis ([reshape_expr], [wp_pure]) sees through them. *)
Notation Lam x e := (FunV BAnon x e) (only parsing).
Notation Let x e1 e2 := (App (Val (Lam (BNamed x) e2)) e1) (only parsing).

Declare Scope expr_scope.
Declare Scope val_scope.
Delimit Scope expr_scope with E.
Delimit Scope val_scope with V.
Bind Scope expr_scope with expr.
Bind Scope val_scope with val.

Notation of_val := Val (only parsing).

Definition to_val (e : expr) : option val :=
  match e with
  | Val v => Some v
  | _ => None
  end.

Lemma to_of_val v : to_val (of_val v) = Some v.
Proof. done. Qed.

Lemma of_to_val e v : to_val e = Some v → of_val v = e.
Proof. destruct e; simpl; try discriminate. by intros [= <-]. Qed.

Global Instance of_val_inj : Inj (=) (=) of_val.
Proof. intros ??. congruence. Qed.

(** The state: one mailbox (a queue of values, oldest first) per
    allocated pid.  Every value is a message. *)
Record state : Type := MkState {
  mailboxes : gmap pid (list val);
}.

(** No prophecy variables, hence no observations. *)
Definition observation : Set := Empty_set.

(** ** Decidable equality and basic instances *)

Global Instance pat_eq_dec : EqDecision pat.
Proof. solve_decision. Defined.

Global Instance expr_eq_dec : EqDecision expr.
Proof.
  unshelve refine (
    fix go (e1 e2 : expr) {struct e1} : Decision (e1 = e2) :=
      let gobrs :=
        fix gobrs (bs1 bs2 : list (pat * expr)) {struct bs1} :
            Decision (bs1 = bs2) :=
          match bs1, bs2 with
          | [], [] => left _
          | (p1, eb1) :: bs1, (p2, eb2) :: bs2 =>
              cast_if_and3 (decide (p1 = p2)) (go eb1 eb2) (gobrs bs1 bs2)
          | _, _ => right _
          end
      in
      match e1, e2 with
      | Val v, Val v' => cast_if (gov v v')
      | Var X, Var X' => cast_if (decide (X = X'))
      | App0 e, App0 e' => cast_if (go e e')
      | App e1 e2, App e1' e2' => cast_if_and (go e1 e1') (go e2 e2')
      | Pair e1 e2, Pair e1' e2' => cast_if_and (go e1 e1') (go e2 e2')
      | Spawn e, Spawn e' => cast_if (go e e')
      | Send e1 e2, Send e1' e2' => cast_if_and (go e1 e1') (go e2 e2')
      | TryRec ps, TryRec ps' => cast_if (decide (ps = ps'))
      | Case e brs, Case e' brs' => cast_if_and (go e e') (gobrs brs brs')
      | _, _ => right _
      end
    with gov (v1 v2 : val) {struct v1} : Decision (v1 = v2) :=
      match v1, v2 with
      | AtomV a, AtomV a' => cast_if (decide (a = a'))
      | PidV p, PidV p' => cast_if (decide (p = p'))
      | PairV w1 w2, PairV w1' w2' => cast_if_and (gov w1 w1') (gov w2 w2')
      | FunV0 f e, FunV0 f' e' =>
          cast_if_and (decide (f = f')) (go e e')
      | FunV f x e, FunV f' x' e' =>
          cast_if_and3 (decide (f = f')) (decide (x = x')) (go e e')
      | _, _ => right _
      end
    for go);
    intuition congruence.
Defined.
Global Instance val_eq_dec : EqDecision val.
Proof. solve_decision. Defined.

Global Instance pat_inhabited : Inhabited pat := populate (PatVar "X").
Global Instance val_inhabited : Inhabited val := populate (AtomV "").
Global Instance expr_inhabited : Inhabited expr := populate (Val inhabitant).
Global Instance state_inhabited : Inhabited state := populate (MkState ∅).

(** ** Substitution

    Substitution descends into closure bodies (a [fun] literal is a
    value whose body may mention earlier [let]-bound variables), stops
    below a binder for the same variable, and leaves the patterns of a
    [TryRec] untouched: they select a message and bind nothing. *)
Fixpoint subst (x : string) (v : val) (e : expr) {struct e} : expr :=
  match e with
  | Val w => Val (subst_val x v w)
  | Var y => if decide (x = y) then Val v else Var y
  | App0 e => App0 (subst x v e)
  | App e1 e2 => App (subst x v e1) (subst x v e2)
  | Pair e1 e2 => Pair (subst x v e1) (subst x v e2)
  | Spawn e => Spawn (subst x v e)
  | Send e1 e2 => Send (subst x v e1) (subst x v e2)
  | TryRec ps => TryRec ps
  | Case e brs =>
      Case (subst x v e)
        ((fix gobrs (brs : list (pat * expr)) : list (pat * expr) :=
            match brs with
            | [] => []
            | (p, eb) :: brs =>
                (p, if pat_binds p x then eb else subst x v eb)
                :: gobrs brs
            end) brs)
  end
with subst_val (x : string) (v : val) (w : val) {struct w} : val :=
  match w with
  | AtomV a => AtomV a
  | PidV p => PidV p
  | PairV w1 w2 => PairV (subst_val x v w1) (subst_val x v w2)
  | FunV0 f e =>
      FunV0 f (if decide (BNamed x = f) then e else subst x v e)
  | FunV f y e =>
      FunV f y
        (if decide (BNamed x = f ∨ BNamed x = y) then e else subst x v e)
  end.

(** Substitution for a [binder]: substituting for the anonymous binder
    is (definitionally) the identity, so beta reduction of an anonymous
    self-name or an ignored parameter leaves the body untouched. *)
Definition subst' (b : binder) (v : val) : expr → expr :=
  match b with BAnon => id | BNamed x => subst x v end.

(** ** Pattern matching

    The three levels of the Operational Semantics chapter: [bind_pat]
    matches one pattern ([bind], the substitution represented as a
    function on expressions), [branch] picks the first clause that
    matches a value, [mailbox_match] ([match]) picks the oldest message
    matched by some pattern. *)
Fixpoint bind_pat (p : pat) (v : val) : option (expr → expr) :=
  match p, v with
  | PatAtom a, AtomV a' => if decide (a' = a) then Some id else None
  | PatAtom _, _ => None
  | PatVar X, _ => Some (subst X v)
  | PatPair p1 p2, PairV v1 v2 =>
      match bind_pat p1 v1, bind_pat p2 v2 with
      | Some θ1, Some θ2 => Some (λ e, θ2 (θ1 e))
      | _, _ => None
      end
  | PatPair _ _, _ => None
  end.

Fixpoint branch (ps : list pat) (v : val) : option (nat * (expr → expr)) :=
  match ps with
  | [] => None
  | p :: ps =>
      match bind_pat p v with
      | Some θ => Some (0, θ)
      | None =>
          match branch ps v with
          | Some (j, θ) => Some (S j, θ)
          | None => None
          end
      end
  end.

Fixpoint mailbox_match (M : list val) (ps : list pat) :
    option (nat * nat * val) :=
  match M with
  | [] => None
  | μ :: M =>
      match branch ps μ with
      | Some (j, _) => Some (j, 0, μ)
      | None =>
          match mailbox_match M ps with
          | Some (j, k, w) => Some (j, S k, w)
          | None => None
          end
      end
  end.

Lemma mailbox_match_Some M ps j k w :
  mailbox_match M ps = Some (j, k, w) →
  M !! k = Some w ∧ ∃ θ, branch ps w = Some (j, θ).
Proof.
  revert k. induction M as [|μ M IH]=> k /=; first done.
  destruct (branch ps μ) as [[j' θ]|] eqn:Hbr.
  - intros [= <- <- <-]. eauto.
  - destruct (mailbox_match M ps) as [[[j' k'] w']|] eqn:Hm; last done.
    intros [= <- <- <-] => /=. by apply IH.
Qed.

Lemma elem_of_list_delete {A} (x : A) k (l : list A) :
  x ∈ delete k l → x ∈ l.
Proof.
  revert k. induction l as [|y l IH]; intros [|k]; simpl; try done.
  - intros ?. apply elem_of_cons. by right.
  - intros [->|?]%elem_of_cons; apply elem_of_cons; eauto.
Qed.

(** Branch selection for [Case]: the body of the first clause whose
    pattern matches, with the clause's binding substitution applied. *)
Fixpoint case_match (brs : list (pat * expr)) (v : val) : option expr :=
  match brs with
  | [] => None
  | (p, e) :: brs =>
      match bind_pat p v with
      | Some θ => Some (θ e)
      | None => case_match brs v
      end
  end.

(** ** Processes

    The expressions of the Iris language are processes (i, e); its
    values are (i, v).  Evaluation contexts act on the expression and
    leave the pid unchanged. *)
Notation proc := (pid * expr)%type.
Notation pval := (pid * val)%type.

Definition pof_val (pv : pval) : proc := (pv.1, Val pv.2).
Definition pto_val (pe : proc) : option pval :=
  match pe with
  | (i, Val v) => Some (i, v)
  | _ => None
  end.

Lemma pto_of_val pv : pto_val (pof_val pv) = Some pv.
Proof. by destruct pv. Qed.
Lemma pof_to_val pe pv : pto_val pe = Some pv → pof_val pv = pe.
Proof.
  destruct pe as [i e]. destruct e; simpl; try discriminate.
  by intros [= <-].
Qed.
Global Instance pof_val_inj : Inj (=) (=) pof_val.
Proof.
  intros [][] ?. by simplify_eq/=.
Qed.

(** ** Evaluation contexts

    Call-by-value, left-to-right.  There is no context for [TryRec] (it
    has no subexpression).  [Let] needs no context of its own: it is an
    application whose left side is already a value. *)
Inductive ectx_item :=
  | App0Ctx                               (* K() *)
  | AppLCtx (e2 : expr)                   (* K(e2) *)
  | AppRCtx (v1 : val)                    (* v1(K) *)
  | PairLCtx (e2 : expr)                  (* {K, e2} *)
  | PairRCtx (v1 : val)                   (* {v1, K} *)
  | SpawnCtx                              (* spawn(K) *)
  | SendLCtx (e2 : expr)                  (* K ! e2 *)
  | SendRCtx (v1 : val)                   (* v1 ! K *)
  | CaseCtx (brs : list (pat * expr)).    (* case K of brs end *)

Definition fill_item (Ki : ectx_item) (e : expr) : expr :=
  match Ki with
  | App0Ctx => App0 e
  | AppLCtx e2 => App e e2
  | AppRCtx v1 => App (Val v1) e
  | PairLCtx e2 => Pair e e2
  | PairRCtx v1 => Pair (Val v1) e
  | SpawnCtx => Spawn e
  | SendLCtx e2 => Send e e2
  | SendRCtx v1 => Send (Val v1) e
  | CaseCtx brs => Case e brs
  end.

Definition pfill_item (Ki : ectx_item) (pe : proc) : proc :=
  (pe.1, fill_item Ki pe.2).
Global Arguments pfill_item _ _ /.
Global Arguments pof_val _ /.

Global Instance ectx_item_eq_dec : EqDecision ectx_item.
Proof. solve_decision. Defined.
Global Instance ectx_item_inhabited : Inhabited ectx_item :=
  populate (AppLCtx inhabitant).

(** ** Head reduction

    The step relation of the Operational Semantics chapter, including
    its [i] component: ⟨(i,e), σ⟩ →h ⟨(i,e'), σ', π⃗⟩. *)
Inductive base_step :
    proc → state → list observation → proc → state → list proc → Prop :=
  | App0S i f e σ :
      base_step (i, App0 (Val (FunV0 f e))) σ []
        (i, subst' f (FunV0 f e) e) σ []
  | AppS i f x e v σ :
      base_step (i, App (Val (FunV f x e)) (Val v)) σ []
        (i, subst' x v (subst' f (FunV f x e) e)) σ []
  | PairS i v1 v2 σ :
      base_step (i, Pair (Val v1) (Val v2)) σ []
        (i, Val (PairV v1 v2)) σ []
  | CaseS i v brs e σ :
      case_match brs v = Some e →
      base_step (i, Case (Val v) brs) σ [] (i, e) σ []
  | SpawnS i j f e σ :
      σ.(mailboxes) !! j = None →
      base_step (i, Spawn (Val (FunV0 f e))) σ []
        (i, Val (PidV j)) (MkState (<[j := []]> σ.(mailboxes)))
        [(j, App0 (Val (FunV0 f e)))]
  | SendS i j v M σ :
      σ.(mailboxes) !! j = Some M →
      base_step (i, Send (Val (PidV j)) (Val v)) σ []
        (i, Val v) (MkState (<[j := M ++ [v]]> σ.(mailboxes)))
        []
  | TryRecSomeS i ps M j k w σ :
      σ.(mailboxes) !! i = Some M →
      mailbox_match M ps = Some (j, k, w) →
      base_step (i, TryRec ps) σ []
        (i, Val (PairV (AtomV "ok") w))
        (MkState (<[i := delete k M]> σ.(mailboxes)))
        []
  | TryRecNoneS i ps M σ :
      σ.(mailboxes) !! i = Some M →
      mailbox_match M ps = None →
      base_step (i, TryRec ps) σ []
        (i, Val (AtomV "none")) σ
        [].

Lemma val_base_stuck pe1 σ1 κ pe2 σ2 efs :
  base_step pe1 σ1 κ pe2 σ2 efs → pto_val pe1 = None.
Proof. by destruct 1. Qed.

(** Fresh pids always exist, so [Spawn] is never stuck. *)
Lemma spawn_fresh σ :
  ∃ p, σ.(mailboxes) !! p = None.
Proof. exists (fresh (dom σ.(mailboxes))). apply not_elem_of_dom, is_fresh. Qed.

(** ** Derived form: blocking receive

      rec(ps) ≜ (fun loop() -> case tryrec(ps) of
                                 none    -> loop();
                                 {ok, X} -> X
                               end
                 end)()

    The failure result is the atom none, the success an {ok, _} pair,
    so the two clauses are disjoint by shape (a received atom none
    arrives wrapped as {ok, none}). *)
Definition recv_loop_body (ps : list pat) : expr :=
  Case (TryRec ps)
    [(PatAtom "none", App0 (Var "loop"));
     (PatPair (PatAtom "ok") (PatVar "X"), Var "X")].

Definition Recv (ps : list pat) : expr :=
  App0 (Val (FunV0 "loop" (recv_loop_body ps))).

(** ** The mixin lemmas and the language instance *)

Lemma fill_item_val Ki pe :
  is_Some (pto_val (pfill_item Ki pe)) → is_Some (pto_val pe).
Proof. destruct pe as [i e]. intros [v ?]. by destruct Ki. Qed.

Global Instance pfill_item_inj Ki : Inj (=) (=) (pfill_item Ki).
Proof.
  destruct Ki; intros [][] ?; simplify_eq/=; auto with f_equal.
Qed.

Lemma fill_item_no_val_inj Ki1 Ki2 pe1 pe2 :
  pto_val pe1 = None → pto_val pe2 = None →
  pfill_item Ki1 pe1 = pfill_item Ki2 pe2 → Ki1 = Ki2.
Proof.
  destruct pe1 as [i1 e1], pe2 as [i2 e2].
  destruct Ki1, Ki2; intros H1 H2 Heq; simplify_eq/=; done.
Qed.

Lemma base_ctx_step_val Ki pe σ1 κ pe2 σ2 efs :
  base_step (pfill_item Ki pe) σ1 κ pe2 σ2 efs → is_Some (pto_val pe).
Proof.
  destruct pe as [i e], Ki; inversion 1; simplify_eq/=; eauto.
Qed.

Lemma mail_lang_mixin :
  EctxiLanguageMixin pof_val pto_val pfill_item base_step.
Proof.
  split; apply _ || eauto using pto_of_val, pof_to_val, val_base_stuck,
    fill_item_val, fill_item_no_val_inj, base_ctx_step_val.
Qed.

(* The derived ectx/language instances re-register projections the ectxi
   instance already provides; those warnings are expected (HeapLang
   silences them the same way). *)
Set Warnings "-redundant-canonical-projection".

Canonical Structure stateO := leibnizO state.
Canonical Structure valO := leibnizO val.
Canonical Structure exprO := leibnizO expr.

Canonical Structure mail_ectxi_lang := EctxiLanguage mail_lang_mixin.
Canonical Structure mail_ectx_lang := EctxLanguageOfEctxi mail_ectxi_lang.
Canonical Structure mail_lang := LanguageOfEctx mail_ectx_lang.

(** ** Sanity checks *)
Module examples.

  (* A single attempt on an empty mailbox is not stuck: it returns the
     atom [none] and leaves everything unchanged. *)
  Example tryrec_none_steps i :
    base_step (i, TryRec [PatAtom "a"])
      (MkState {[ i := [] ]}) []
      (i, Val (AtomV "none")) (MkState {[ i := [] ]})
      [].
  Proof. apply (TryRecNoneS _ _ []); [by simplify_map_eq|done]. Qed.

  (* Selective receive: in mailbox [c; b], message b (position 1)
     matches pattern b (clause 1). *)
  Example match_is_selective :
    mailbox_match [AtomV "c"; AtomV "b"] [PatAtom "a"; PatAtom "b"]
    = Some (1, 1, AtomV "b").
  Proof. reflexivity. Qed.

  (* A variable pattern matches any message, so the head of the mailbox
     is selected. *)
  Example match_var_takes_head :
    mailbox_match [AtomV "c"; AtomV "b"] [PatAtom "a"; PatVar "X"]
    = Some (1, 0, AtomV "c").
  Proof. reflexivity. Qed.

  (* Nested pair patterns select structured messages: {req, {i, a}}
     matches {req, {X, Y}} and binds the components. *)
  Example match_pairs i :
    mailbox_match
      [AtomV "x"; PairV (AtomV "req") (PairV (PidV i) (AtomV "a"))]
      [PatPair (PatAtom "req") (PatPair (PatVar "X") (PatVar "Y"))]
    = Some (0, 1, PairV (AtomV "req") (PairV (PidV i) (AtomV "a"))).
  Proof. reflexivity. Qed.

  (* Spawn consumes an evaluated nullary closure; the new process
     applies it. *)
  Example spawn_steps i f (e : expr) :
    base_step (i, Spawn (Val (FunV0 f e))) (MkState ∅) []
      (i, Val (PidV 1%positive)) (MkState {[ 1%positive := [] ]})
      [(1%positive, App0 (Val (FunV0 f e)))].
  Proof. apply SpawnS, lookup_empty. Qed.

End examples.
