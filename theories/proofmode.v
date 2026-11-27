From iris.proofmode Require Import coq_tactics reduction spec_patterns.
From iris.proofmode Require Export proofmode.
From MailLang Require Export lifting notation.
From iris.prelude Require Import options.
Import uPred.

(** * MailLang: proof mode tactics, ported from HeapLang's
      [tactics.v]/[proofmode.v].  Expressions of the language are
      processes (i, e); evaluation contexts act on the expression
      component, so [reshape_expr] decomposes the second component and
      carries the pid along. *)

Ltac reshape_expr e tac :=
  let rec go i K e :=
    match e with
    | _ => tac i K e
    | App0 ?e1 => add_item i App0Ctx K e1
    | App (Val ?v1) ?e2 => add_item i (AppRCtx v1) K e2
    | App ?e1 ?e2 => add_item i (AppLCtx e2) K e1
    | Pair (Val ?v1) ?e2 => add_item i (PairRCtx v1) K e2
    | Pair ?e1 ?e2 => add_item i (PairLCtx e2) K e1
    | Spawn ?e1 => add_item i SpawnCtx K e1
    | Send (Val ?v1) ?e2 => add_item i (SendRCtx v1) K e2
    | Send ?e1 ?e2 => add_item i (SendLCtx e2) K e1
    | Case ?e0 ?brs => add_item i (CaseCtx brs) K e0
    end
  with add_item i Ki K e := go i (Ki :: K) e
  in
  lazymatch e with
  | (?i, ?einner) => go i (@nil ectx_item) einner
  end.

Lemma tac_wp_expr_eval `{!mailGS_gen hlc Σ} Δ s E Φ e e' :
  (∀ (e'' := e'), e = e'') →
  envs_entails Δ (WP e' @ s; E {{ Φ }}) →
  envs_entails Δ (WP e @ s; E {{ Φ }}).
Proof. by intros ->. Qed.

Tactic Notation "wp_expr_eval" tactic3(t) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (wp ?s ?E ?e ?Q) =>
      notypeclasses refine (tac_wp_expr_eval _ _ _ _ e _ _ _);
        [let x := fresh in intros x; t; unfold x; reflexivity|]
  | _ => fail "wp_expr_eval: not a 'wp'"
  end.
Ltac wp_expr_simpl := wp_expr_eval simpl.

Lemma tac_wp_pure `{!mailGS_gen hlc Σ} Δ Δ' s E K e1 e2 φ n Φ :
  PureExec φ n e1 e2 →
  φ →
  MaybeIntoLaterNEnvs n Δ Δ' →
  envs_entails Δ' (WP (fill K e2) @ s; E {{ Φ }}) →
  envs_entails Δ (WP (fill K e1) @ s; E {{ Φ }}).
Proof.
  rewrite envs_entails_unseal=> ??? HΔ'. rewrite into_laterN_env_sound /=.
  (* We want [pure_exec_fill] to be available to TC search locally. *)
  pose proof @pure_exec_fill.
  rewrite HΔ' -lifting.wp_pure_step_later //.
  iIntros "Hwp !> _" => //.
Qed.

Lemma tac_wp_value_nofupd `{!mailGS_gen hlc Σ} Δ s E Φ i v :
  envs_entails Δ (Φ (i, v)) →
  envs_entails Δ (WP (i, Val v) @ s; E {{ Φ }}).
Proof. rewrite envs_entails_unseal=> ->. by apply wp_value. Qed.

Lemma tac_wp_value `{!mailGS_gen hlc Σ} Δ s E (Φ : pval → iPropI Σ) i v :
  envs_entails Δ (|={E}=> Φ (i, v)) →
  envs_entails Δ (WP (i, Val v) @ s; E {{ Φ }}).
Proof. rewrite envs_entails_unseal=> ->. by rewrite wp_value_fupd. Qed.

Ltac wp_value_head :=
  lazymatch goal with
  | |- envs_entails _ (wp ?s ?E (?i, Val ?v) (λ _, fupd ?E _ _)) =>
      eapply tac_wp_value_nofupd
  | |- envs_entails _ (wp ?s ?E (?i, Val ?v) (λ _, wp _ ?E _ _)) =>
      eapply tac_wp_value_nofupd
  | |- envs_entails _ (wp ?s ?E (?i, Val ?v) _) =>
      eapply tac_wp_value
  end.

Ltac wp_finish :=
  wp_expr_simpl;      (* simplify occurrences of [subst]/[fill] *)
  try wp_value_head;  (* in case we have reached a value, get rid of the WP *)
  pm_prettify.

Tactic Notation "wp_pure" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (wp ?s ?E ?e ?Q) =>
      let e := eval simpl in e in
      reshape_expr e ltac:(fun i K e' =>
        unify e' efoc;
        eapply (tac_wp_pure _ _ _ _ K (i, e'));
        [tc_solve          (* PureExec *)
        |try (exact I); try reflexivity
                           (* the pure side condition *)
        |tc_solve          (* IntoLaters *)
        |wp_finish         (* new goal *)
        ])
      || fail "wp_pure: cannot find" efoc "in" e "or" efoc "is not a redex"
  | _ => fail "wp_pure: not a 'wp'"
  end.
Tactic Notation "wp_pure" :=
  wp_pure _.

Tactic Notation "wp_pures" :=
  iStartProof;
  first [ (* The `;[]` makes sure that no side-condition magically spawns. *)
          progress repeat (wp_pure _; [])
        | wp_finish (* In case wp_pures is called when no redex is present *)
        ].

Tactic Notation "wp_app0" := wp_pure (App0 _); wp_finish.
Tactic Notation "wp_app" := wp_pure (App _ _); wp_finish.
Tactic Notation "wp_let" :=
  wp_pure (App (Val (FunV BAnon _ _)) _); wp_finish.
Tactic Notation "wp_case" := wp_pure (Case _ _); wp_finish.
Tactic Notation "wp_pair" := wp_pure (Pair _ _); wp_finish.

Lemma tac_wp_bind `{!mailGS_gen hlc Σ} K Δ s E Φ e f :
  f = (λ e, fill K e) → (* as an eta expanded hypothesis so that we can `simpl` it *)
  envs_entails Δ (WP e @ s; E {{ v, WP f (pof_val v) @ s; E {{ Φ }} }})%I →
  envs_entails Δ (WP fill K e @ s; E {{ Φ }}).
Proof. rewrite envs_entails_unseal=> -> ->. by apply: wp_bind. Qed.

Ltac wp_bind_core K e' :=
  lazymatch eval hnf in K with
  | [] => idtac
  | _ =>
      eapply (tac_wp_bind K _ _ _ _ e');
      [simpl; reflexivity|reduction.pm_prettify]
  end.

Tactic Notation "wp_bind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (wp ?s ?E ?e ?Q) =>
      first [ reshape_expr e ltac:(fun i K e' =>
                unify e' efoc; wp_bind_core K (i, e'))
            | fail 1 "wp_bind: cannot find" efoc "in" e ]
  | _ => fail "wp_bind: not a 'wp'"
  end.
