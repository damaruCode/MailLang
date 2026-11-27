From iris.program_logic Require Import language ectx_language ectxi_language.
From stdpp Require Import binders strings gmap.
From MailLang Require Import lang.
From iris.prelude Require Import options.

(** * MailLang: closedness metatheory.

    MailLang's substitution is rename-free (capture-permitting) and
    descends into closure bodies; it is only adequate because every
    value substituted at runtime is closed.  This file proves that
    invariant: closedness of a configuration (all running expressions
    and all mailbox contents closed) is preserved by every step, so a
    closed program only ever substitutes closed values and no capture
    can occur.  Mirrors HeapLang's metatheory.v. *)

(** ** Closedness *)

Fixpoint pat_vars (p : pat) : list string :=
  match p with
  | PatAtom _ => []
  | PatVar X => [X]
  | PatPair p1 p2 => pat_vars p1 ++ pat_vars p2
  end.

Lemma pat_binds_spec p x : pat_binds p x = true ↔ x ∈ pat_vars p.
Proof.
  induction p; simpl.
  - split; [done|intros ?%elem_of_nil; done].
  - rewrite bool_decide_eq_true list_elem_of_singleton. naive_solver.
  - rewrite orb_true_iff elem_of_app. naive_solver.
Qed.

(** [is_closed_expr X e]: all free variables of [e] are in [X].
    Closures bind their self-name (and parameter); [Case] clauses bind
    their pattern's variables; [TryRec] patterns bind nothing. *)
Fixpoint is_closed_expr (X : list string) (e : expr) : bool :=
  match e with
  | Val v => is_closed_val X v
  | Var x => bool_decide (x ∈ X)
  | App0 e => is_closed_expr X e
  | App e1 e2 | Pair e1 e2 | Send e1 e2 =>
      is_closed_expr X e1 && is_closed_expr X e2
  | Spawn e => is_closed_expr X e
  | TryRec ps => true
  | Case e brs =>
      is_closed_expr X e &&
      forallb (λ pe, is_closed_expr (pat_vars pe.1 ++ X) pe.2) brs
  end
with is_closed_val (X : list string) (v : val) : bool :=
  match v with
  | AtomV _ | PidV _ => true
  | PairV v1 v2 => is_closed_val X v1 && is_closed_val X v2
  | FunV0 f e => is_closed_expr (f :b: X) e
  | FunV f x e => is_closed_expr (f :b: x :b: X) e
  end.

Lemma cons_binder_subseteq (b : binder) (Xs Ys : list string) :
  Xs ⊆ Ys → b :b: Xs ⊆ b :b: Ys.
Proof. destruct b; set_solver. Qed.

(** ** Weakening *)

Lemma is_closed_expr_weaken e Xs Ys :
  is_closed_expr Xs e → Xs ⊆ Ys → is_closed_expr Ys e.
Proof.
  revert e Xs Ys.
  fix IH 1 with
    (IHv (v : val) {struct v} :
      ∀ Xs Ys, is_closed_val Xs v → Xs ⊆ Ys → is_closed_val Ys v).
  - intros e Xs Ys He Hsub. destruct e; simpl in *;
      repeat match goal with
      | H : Is_true (_ && _) |- _ => apply andb_True in H as [??]
      | |- Is_true (_ && _) => apply andb_True; split
      end; eauto.
    + (* Var *) apply bool_decide_pack. apply Hsub.
      by eapply bool_decide_unpack.
    + (* Case: clauses *)
      match goal with H : Is_true (forallb _ _) |- _ => revert H end.
      induction brs as [|[p eb] brs IHbrs]; simpl; first done.
      intros [Heb Hbrs]%andb_True. apply andb_True.
      split; last by apply IHbrs.
      eapply IH; first done. set_solver.
  - intros v Xs Ys Hv Hsub. destruct v; simpl in *;
      repeat match goal with
      | H : Is_true (_ && _) |- _ => apply andb_True in H as [??]
      | |- Is_true (_ && _) => apply andb_True; split
      end; eauto using cons_binder_subseteq.
Qed.

Lemma is_closed_val_weaken v Xs Ys :
  is_closed_val Xs v → Xs ⊆ Ys → is_closed_val Ys v.
Proof.
  revert v Xs Ys.
  fix IHv 1 with
    (IH (e : expr) {struct e} :
      ∀ Xs Ys, is_closed_expr Xs e → Xs ⊆ Ys → is_closed_expr Ys e).
  - intros v Xs Ys Hv Hsub. destruct v; simpl in *;
      repeat match goal with
      | H : Is_true (_ && _) |- _ => apply andb_True in H as [??]
      | |- Is_true (_ && _) => apply andb_True; split
      end; eauto using cons_binder_subseteq.
  - intros e Xs Ys He Hsub. destruct e; simpl in *;
      repeat match goal with
      | H : Is_true (_ && _) |- _ => apply andb_True in H as [??]
      | |- Is_true (_ && _) => apply andb_True; split
      end; eauto.
    + (* Var *) apply bool_decide_pack. apply Hsub.
      by eapply bool_decide_unpack.
    + (* Case: clauses *)
      match goal with H : Is_true (forallb _ _) |- _ => revert H end.
      induction brs as [|[p eb] brs IHbrs]; simpl; first done.
      intros [Heb Hbrs]%andb_True. apply andb_True.
      split; last by apply IHbrs.
      eapply IH; first done. set_solver.
Qed.

(** ** Substitution preserves closedness *)

Lemma is_closed_expr_subst e Xs y v :
  is_closed_val [] v →
  is_closed_expr (y :: Xs) e →
  is_closed_expr Xs (subst y v e).
Proof.
  revert e Xs y v.
  fix IH 1 with
    (IHv (w : val) {struct w} :
      ∀ Xs y v,
        is_closed_val [] v →
        is_closed_val (y :: Xs) w →
        is_closed_val Xs (subst_val y v w)).
  - intros e Xs y v Hv He. destruct e; simpl in *;
      repeat match goal with
      | H : Is_true (_ && _) |- _ => apply andb_True in H as [??]
      | |- Is_true (_ && _) => apply andb_True; split
      end; eauto.
    + (* Var *) destruct (decide (y = X)) as [->|Hne]; simpl.
      * eapply is_closed_val_weaken; [done|set_solver].
      * apply bool_decide_unpack in He. apply bool_decide_pack.
        set_solver.
    + (* Case: clauses *)
      match goal with H : Is_true (forallb _ _) |- _ => revert H end.
      induction brs as [|[p eb] brs IHbrs]; simpl; first done.
      intros [Heb Hbrs]%andb_True. apply andb_True.
      split; last by apply IHbrs.
      destruct (pat_binds p y) eqn:Hbind; simpl.
      * eapply is_closed_expr_weaken; first done.
        apply pat_binds_spec in Hbind. set_solver.
      * eapply IH; first done.
        eapply is_closed_expr_weaken; first done. set_solver.
  - intros w Xs y v Hv Hw. destruct w as [a|p|w1 w2|f eb|f x eb];
      simpl in *;
      repeat match goal with
      | H : Is_true (_ && _) |- _ => apply andb_True in H as [??]
      | |- Is_true (_ && _) => apply andb_True; split
      end; eauto.
    + (* FunV0 *) case_decide; simplify_eq; simpl.
      * eapply is_closed_expr_weaken; first done. set_solver.
      * eapply IH; first done.
        eapply is_closed_expr_weaken; first done.
        destruct f; set_solver.
    + (* FunV *) case_decide; simplify_eq; simpl.
      * eapply is_closed_expr_weaken; first done.
        match goal with H : _ ∨ _ |- _ =>
          destruct H; simplify_eq; [destruct x|destruct f]; set_solver
        end.
      * eapply IH; first done.
        eapply is_closed_expr_weaken; first done.
        destruct f, x; set_solver.
Qed.

Lemma is_closed_expr_subst' e Xs b v :
  is_closed_val [] v →
  is_closed_expr (b :b: Xs) e →
  is_closed_expr Xs (subst' b v e).
Proof. destruct b; simpl; eauto using is_closed_expr_subst. Qed.

(** ** Pattern matching produces closed results *)

Lemma bind_pat_closed p v θ Xs e :
  bind_pat p v = Some θ →
  is_closed_val [] v →
  is_closed_expr (pat_vars p ++ Xs) e →
  is_closed_expr Xs (θ e).
Proof.
  revert v θ Xs e. induction p as [a|y|p1 IH1 p2 IH2];
    intros v θ Xs e; simpl.
  - (* PatAtom *) destruct v; try done. case_decide; last done.
    by intros [= <-] _ He.
  - (* PatVar *) intros [= <-] Hv He. by eapply is_closed_expr_subst.
  - (* PatPair *) destruct v as [| |v1 v2| |]; try done.
    destruct (bind_pat p1 v1) as [θ1|] eqn:H1; last done.
    destruct (bind_pat p2 v2) as [θ2|] eqn:H2; last done.
    intros [= <-] [Hv1 Hv2]%andb_True He.
    eapply IH2; [done..|].
    eapply IH1; [done..|].
    eapply is_closed_expr_weaken; first done.
    by rewrite -app_assoc.
Qed.

Lemma case_match_closed brs v Xs e :
  case_match brs v = Some e →
  is_closed_val [] v →
  Is_true (forallb (λ pe, is_closed_expr (pat_vars pe.1 ++ Xs) pe.2) brs) →
  is_closed_expr Xs e.
Proof.
  induction brs as [|[p eb] brs IHbrs]; simpl; first done.
  destruct (bind_pat p v) as [θ|] eqn:Hbind.
  - intros [= <-] Hv [Heb _]%andb_True. by eapply bind_pat_closed.
  - intros Hcm Hv [_ Hbrs]%andb_True. by apply IHbrs.
Qed.

(** ** Preservation *)

(** A closed state: every message in every mailbox is closed. *)
Definition closed_state (σ : state) : Prop :=
  map_Forall (λ _ M, Forall (λ v, is_closed_val [] v) M) σ.(mailboxes).

Definition closed_proc (pe : proc) : Prop := is_closed_expr [] pe.2.

Lemma base_step_closed pe σ κ pe' σ' efs :
  base_step pe σ κ pe' σ' efs →
  closed_proc pe → closed_state σ →
  closed_proc pe' ∧ closed_state σ' ∧ Forall closed_proc efs.
Proof.
  rewrite /closed_proc /closed_state.
  destruct 1; simpl; intros He Hσ;
    repeat match goal with
    | H : Is_true (_ && _) |- _ => apply andb_True in H as [??]
    end.
  - (* App0S *) split_and!; [|done..].
    by eapply is_closed_expr_subst'.
  - (* AppS *) split_and!; [|done..].
    eapply is_closed_expr_subst'; first done.
    eapply is_closed_expr_subst'; first done.
    eapply is_closed_expr_weaken; first done. destruct x; set_solver.
  - (* PairS *) split_and!; [|done..]. simpl.
    by destruct (is_closed_val [] v1), (is_closed_val [] v2).
  - (* CaseS *) split_and!; [|done..]. by eapply case_match_closed.
  - (* SpawnS *) split_and!; [done| |].
    + apply map_Forall_insert_2; [by apply Forall_nil|done].
    + by apply Forall_singleton.
  - (* SendS *) split_and!; [done| |done].
    apply map_Forall_insert_2; last done.
    apply Forall_app. split; last by apply Forall_singleton.
    by eapply (Hσ j).
  - (* TryRecSomeS *)
    assert (Forall (λ v, is_closed_val [] v) M) as HM by by eapply (Hσ i).
    rewrite Forall_forall in HM.
    split_and!; [| |done].
    + simpl.
      match goal with HH : mailbox_match _ _ = _ |- _ =>
        apply mailbox_match_Some in HH as [Hlk _] end.
      apply HM. by eapply list_elem_of_lookup_2.
    + apply map_Forall_insert_2; last done.
      apply Forall_forall. intros μ Hμ%elem_of_list_delete.
      by apply HM.
  - (* TryRecNoneS *) by split_and!.
Qed.

(** Closedness of evaluation contexts. *)
Definition is_closed_ectx_item (X : list string) (Ki : ectx_item) : bool :=
  match Ki with
  | App0Ctx | SpawnCtx => true
  | AppLCtx e2 | PairLCtx e2 | SendLCtx e2 => is_closed_expr X e2
  | AppRCtx v1 | PairRCtx v1 | SendRCtx v1 => is_closed_val X v1
  | CaseCtx brs =>
      forallb (λ pe, is_closed_expr (pat_vars pe.1 ++ X) pe.2) brs
  end.

Lemma is_closed_fill_item Xs Ki (pe : proc) :
  is_closed_expr Xs (pfill_item Ki pe).2 ↔
  is_closed_ectx_item Xs Ki ∧ is_closed_expr Xs pe.2.
Proof. destruct Ki; simpl; rewrite ?andb_True; naive_solver. Qed.

Lemma is_closed_fill Xs (K : list ectx_item) (pe : proc) :
  is_closed_expr Xs (foldl (flip pfill_item) pe K).2 ↔
  Forall (λ Ki, is_closed_ectx_item Xs Ki) K ∧ is_closed_expr Xs pe.2.
Proof.
  revert pe. induction K as [|Ki K IHK]; intros pe; simpl.
  - rewrite Forall_nil. naive_solver.
  - rewrite IHK Forall_cons /= is_closed_fill_item. naive_solver.
Qed.

Lemma prim_step_closed (pe pe' : proc) σ κ σ' efs :
  prim_step (Λ := mail_ectx_lang) pe σ κ pe' σ' efs →
  closed_proc pe → closed_state σ →
  closed_proc pe' ∧ closed_state σ' ∧ Forall closed_proc efs.
Proof.
  destruct 1 as [K pe1' pe2' H1 H2 Hstep]; simplify_eq.
  rewrite /closed_proc !is_closed_fill. intros [HK He] Hσ.
  edestruct base_step_closed as (?&?&?); [done..|].
  auto.
Qed.

(** The headline: closedness of a configuration (all running processes
    and all mailbox contents closed) is preserved by every step of the
    pool semantics, under every schedule.  Hence a closed program only
    ever substitutes closed values and the rename-free substitution
    never captures. *)
Definition closed_cfg (ρ : cfg mail_lang) : Prop :=
  Forall closed_proc ρ.1 ∧ closed_state ρ.2.

Lemma step_closed ρ κ ρ' :
  step ρ κ ρ' → closed_cfg ρ → closed_cfg ρ'.
Proof.
  destruct 1 as [pe1 σ1 pe2 σ2 efs t1 t2 H1 H2 Hstep]; simplify_eq.
  rewrite /closed_cfg /=. intros [Ht Hσ].
  apply Forall_app in Ht as [Ht1 [Hpe Ht2]%Forall_cons].
  edestruct prim_step_closed as (?&?&?); [done..|].
  split; last done.
  rewrite Forall_app Forall_cons Forall_app. split_and!; done.
Qed.

Lemma erased_step_closed ρ ρ' :
  erased_step ρ ρ' → closed_cfg ρ → closed_cfg ρ'.
Proof. intros [κ ?]. by eapply step_closed. Qed.

Lemma rtc_erased_step_closed ρ ρ' :
  rtc erased_step ρ ρ' → closed_cfg ρ → closed_cfg ρ'.
Proof. induction 1; eauto using erased_step_closed. Qed.

(** The initial configuration of a closed program is closed. *)
Lemma initial_cfg_closed (i : pid) (e : expr) (σ : state) :
  is_closed_expr [] e → closed_state σ →
  closed_cfg ([(i, e)], σ).
Proof. intros ??. split; [by apply Forall_singleton|done]. Qed.
