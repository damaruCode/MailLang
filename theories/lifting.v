From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Export gen_heap.
From iris.program_logic Require Export weakestpre.
From iris.program_logic Require Import ectx_lifting.
From MailLang Require Export lang.
From iris.prelude Require Import options.

(** * MailLang: ghost state and primitive proof rules.

    The analogue of HeapLang's [primitive_laws.v].  The mailbox map is
    tracked with Iris's generic [gen_heap] machinery at
    [pid ↦ list val]; mailbox ownership [p ↦ M] is the plain gen_heap
    points-to.  The two outcomes of [TryRec] are distinguished by the
    shape of the result (the atom none vs the pair {ok, μ}), so no
    extra fact about mailbox contents is needed. *)

Class mailGS_gen hlc Σ := MailGS {
  mailGS_invGS : invGS_gen hlc Σ;
  #[global] mailGS_gen_heapGS :: gen_heapGS pid (list val) Σ;
}.
Notation mailGS := (mailGS_gen HasLc).

Global Program Instance mailGS_irisGS `{!mailGS_gen hlc Σ} :
    irisGS_gen hlc mail_lang Σ := {
  iris_invGS := mailGS_invGS;
  state_interp σ _ κs _ := gen_heap_interp σ.(mailboxes);
  fork_post _ := True%I;
  num_laters_per_step _ := 0;
}.
Next Obligation. intros. by iIntros "$". Qed.

(** Mailbox ownership, the [p ↦ m̄] of the rules: the plain gen_heap
    points-to. *)
Notation "p ↦ M" := (pointsto p (DfracOwn 1) M)
  (at level 20, format "p  ↦  M") : bi_scope.

Global Instance into_val_val i v :
  IntoVal (Λ:=mail_lang) (i, Val v) (i, v).
Proof. done. Qed.
Global Instance as_val_val i v : AsVal (Λ:=mail_lang) (i, Val v).
Proof. by eexists (i, v). Qed.

(** Inversion on [base_step] hypotheses, as in HeapLang. *)
Ltac inv_base_step :=
  repeat match goal with
  | _ => progress simplify_map_eq/=
  | H : pto_val _ = Some _ |- _ => apply pof_to_val in H
  | H : base_step ?e _ _ _ _ _ |- _ =>
      try (is_var e; fail 1);
      inversion H; subst; clear H
  end.

Section lifting.
Context `{!mailGS_gen hlc Σ}.
Implicit Types Φ : pval → iProp Σ.
Implicit Types i j p : pid.
Implicit Types M : list val.

(** ** Pure steps: the App0, App, Pair, and Case rules of the semantics.
    The derived [Let x (Val v) e] is the beta redex
    [App (Val (FunV BAnon x e)) (Val v)], so [pure_app] covers it, with
    [subst' BAnon … = id] making the reduct literally [subst' x v e]. *)

Global Instance pure_app0 i f (e : expr) :
  PureExec (Λ:=mail_lang) True 1
    (i, App0 (Val (FunV0 f e))) (i, subst' f (FunV0 f e) e).
Proof.
  intros _. apply nsteps_once, pure_base_step_pure_step. split.
  - intros σ. eexists _, _, _. by econstructor.
  - intros σ1 κ e2' σ2 efs Hstep. by inv_base_step.
Qed.

Global Instance pure_app i f x (e : expr) (v : val) :
  PureExec (Λ:=mail_lang) True 1
    (i, App (Val (FunV f x e)) (Val v))
    (i, subst' x v (subst' f (FunV f x e) e)).
Proof.
  intros _. apply nsteps_once, pure_base_step_pure_step. split.
  - intros σ. eexists _, _, _. by econstructor.
  - intros σ1 κ e2' σ2 efs Hstep. by inv_base_step.
Qed.

Global Instance pure_pair i (v1 v2 : val) :
  PureExec (Λ:=mail_lang) True 1
    (i, Pair (Val v1) (Val v2)) (i, Val (PairV v1 v2)).
Proof.
  intros _. apply nsteps_once, pure_base_step_pure_step. split.
  - intros σ. eexists _, _, _. by econstructor.
  - intros σ1 κ e2' σ2 efs Hstep. by inv_base_step.
Qed.

Global Instance pure_case i (v : val) brs (e : expr) :
  PureExec (Λ:=mail_lang) (case_match brs v = Some e) 1
    (i, Case (Val v) brs) (i, e).
Proof.
  intros Hm. apply nsteps_once, pure_base_step_pure_step. split.
  - intros σ. eexists _, _, _. by econstructor.
  - intros σ1 κ e2' σ2 efs Hstep. inv_base_step. naive_solver.
Qed.

(** ** Atomicity

    [Spawn], [Pair], [Send], and [TryRec] step to a value in one
    step. *)
Local Ltac solve_atomic :=
  apply strongly_atomic_atomic, ectx_language_atomic;
    [inversion 1; simplify_eq/=; eauto
    |apply ectxi_language_sub_redexes_are_values;
      intros Ki [i' e'] Hfill; destruct Ki; simplify_eq/=; eauto].

Global Instance spawn_atomic a i (v : val) :
  Atomic (Λ:=mail_lang) a (i, Spawn (Val v)).
Proof. solve_atomic. Qed.
Global Instance pair_atomic a i (v1 v2 : val) :
  Atomic (Λ:=mail_lang) a (i, Pair (Val v1) (Val v2)).
Proof. solve_atomic. Qed.
Global Instance send_atomic a i j (v : val) :
  Atomic (Λ:=mail_lang) a (i, Send (Val (PidV j)) (Val v)).
Proof. solve_atomic. Qed.
Global Instance tryrec_atomic a i ps :
  Atomic (Λ:=mail_lang) a (i, TryRec ps).
Proof. solve_atomic. Qed.

(** ** Spawn

    The argument is an evaluated nullary closure; the new process is
    (p, v()) and begins by applying it.  The premise is a view shift
    receiving the fresh, empty mailbox. *)
Lemma wp_spawn s E i f (e : expr) Φ :
  ▷ (∀ p, p ↦ [] ={E}=∗
       WP (p, App0 (Val (FunV0 f e))) @ s; ⊤ {{ _, True }} ∗
       Φ (i, PidV p)) -∗
  WP (i, Spawn (Val (FunV0 f e))) @ s; E {{ Φ }}.
Proof.
  iIntros "H". iApply wp_lift_atomic_base_step; [done|].
  iIntros (σ1 ns κ κs nt) "Hσ !>". iSplit.
  { iPureIntro. destruct (spawn_fresh σ1) as [p Hp].
    eexists _, _, _, _. by econstructor. }
  iIntros "!>" (e2 σ2 efs Hstep) "_"; inv_base_step.
  iMod (gen_heap_alloc _ _ [] with "Hσ") as "(Hσ & Hp & _)"; first done.
  iMod ("H" with "Hp") as "[Hwp HΦ]".
  iModIntro. iFrame.
Qed.

(** ** Send: {p ↦ m̄} p ! v {w. w = v ∗ p ↦ m̄ ++ [v]} — any value is a
    message. *)
Lemma wp_send s E i j (v : val) M :
  {{{ ▷ j ↦ M }}}
    (i, Send (Val (PidV j)) (Val v)) @ s; E
  {{{ RET (i, v); j ↦ (M ++ [v]) }}}.
Proof.
  iIntros (Φ) ">Hp HΦ".
  iApply wp_lift_atomic_base_step; [done|].
  iIntros (σ1 ns κ κs nt) "Hσ".
  iDestruct (gen_heap_valid with "Hσ Hp") as %Hlook.
  iModIntro. iSplit.
  { iPureIntro. eexists _, _, _, _. by econstructor. }
  iIntros "!>" (e2 σ2 efs Hstep) "_"; inv_base_step.
  iMod (gen_heap_update _ _ _ (M ++ [v]) with "Hσ Hp") as "[Hσ Hp]".
  iModIntro. iFrame. simpl. iSplitL; [|done].
  by iApply "HΦ".
Qed.

(** ** TryRec

    One attempt on the process's own mailbox; the postcondition is the
    [Recv_i(m̄, p̄at, w)] of the rules chapter.  The two outcomes are
    distinguished by the shape of the result. *)
Definition recv_post (i : pid) (M : list val) (ps : list pat)
    (w : val) : iProp Σ :=
  ((⌜mailbox_match M ps = None ∧ w = AtomV "none"⌝ ∗ i ↦ M) ∨
   (∃ (j k : nat) (μ : val),
     ⌜mailbox_match M ps = Some (j, k, μ) ∧ w = PairV (AtomV "ok") μ⌝ ∗
     i ↦ delete k M))%I.

Lemma wp_tryrec s E i ps M :
  {{{ ▷ i ↦ M }}}
    (i, TryRec ps) @ s; E
  {{{ w, RET (i, w); recv_post i M ps w }}}.
Proof.
  iIntros (Φ) ">Hp HΦ".
  iApply wp_lift_atomic_base_step; [done|].
  iIntros (σ1 ns κ κs nt) "Hσ".
  iDestruct (gen_heap_valid with "Hσ Hp") as %Hlook.
  iModIntro. iSplit.
  { iPureIntro. destruct (mailbox_match M ps) as [[[j k] w]|] eqn:Hm.
    - eexists _, _, _, _. by eapply TryRecSomeS.
    - eexists _, _, _, _. by eapply TryRecNoneS. }
  iIntros "!>" (e2 σ2 efs Hstep) "_"; inv_base_step.
  - (* a message matched *)
    iMod (gen_heap_update _ _ _ (delete k M) with "Hσ Hp") as "[Hσ Hp]".
    iModIntro. iFrame "Hσ". simpl. iSplitL; [|done].
    iApply "HΦ". iRight. iExists _, _, _. iFrame "Hp". by iPureIntro.
  - (* nothing matched *)
    iModIntro. iFrame "Hσ". simpl. iSplitL; [|done].
    iApply "HΦ". iLeft. by iFrame.
Qed.

(** Determined corollaries. *)
Lemma wp_tryrec_some s E i ps M (j k : nat) (μ : val) :
  mailbox_match M ps = Some (j, k, μ) →
  {{{ ▷ i ↦ M }}}
    (i, TryRec ps) @ s; E
  {{{ RET (i, PairV (AtomV "ok") μ); i ↦ delete k M }}}.
Proof.
  iIntros (Hm Φ) "Hp HΦ".
  iApply (wp_tryrec with "Hp").
  iIntros "!>" (w) "[[[%Hm' _] _]|H]"; first congruence.
  iDestruct "H" as (j' k' μ') "[(%Hm' & %Hw) Hp]".
  rewrite Hm in Hm'. simplify_eq. iApply "HΦ". by iFrame.
Qed.

Lemma wp_tryrec_none s E i ps M :
  mailbox_match M ps = None →
  {{{ ▷ i ↦ M }}}
    (i, TryRec ps) @ s; E
  {{{ RET (i, AtomV "none"); i ↦ M }}}.
Proof.
  iIntros (Hm Φ) "Hp HΦ".
  iApply (wp_tryrec with "Hp").
  iIntros "!>" (w) "[[[_ %Hw] Hp]|H]".
  - simplify_eq. by iApply "HΦ".
  - iDestruct "H" as (j k μ) "[(%Hm' & _) _]". congruence.
Qed.

End lifting.
