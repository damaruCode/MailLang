From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
From MailLang Require Import lang metatheory notation lifting proofmode derived_laws.
From iris.prelude Require Import options.

(** * Verification of the running example (Program Logic chapter).

    The Erlang source (thesis fig. 2.1):

      f() ->
          receive
              a -> ok;
              X -> err ! X
          end.

      main() ->
          P = spawn(fun f/0),
          P ! a.

    [err ! X] sends to the atom err, which is not a pid, so executing
    it is unsafe (stuck).  Safety requires that the spawned process
    only ever receives the message a — which holds because nobody sends
    anything else. *)

(** The program is written directly in MailLang (in HeapLang-style
    notation); the Erlang source above is translated by hand in the
    thesis. *)
Definition f_core : expr :=
  case: recv: [ #"a" ; "X" ] of
    [ #"a" -> #"ok" ;
      "X"  -> #"err" ! "X" ]
  end.

Definition prog : expr :=
  (let: "f" := rec: "f" := f_core in
   let: "P" := Spawn "f" in
   "P" ! #"a")%E.

(** The program is closed, so by the closedness metatheory every
    reachable configuration is closed: the rename-free substitution
    only ever substitutes closed values and never captures. *)
Lemma prog_closed : is_closed_expr [] prog.
Proof. by vm_compute. Qed.

Lemma prog_cfg_closed i σ ρ :
  closed_state σ →
  rtc erased_step ([(i, prog)], σ) ρ →
  closed_cfg ρ.
Proof.
  intros Hσ Hsteps. eapply rtc_erased_step_closed; first done.
  apply initial_cfg_closed; auto using prog_closed.
Qed.

Section proof.
Context `{!mailGS Σ}.

Definition N := nroot .@ "mailbox".

(** The child's mailbox invariant: it only ever contains the message
    a. *)
Definition only_a (M : list val) : iProp Σ :=
  ⌜∀ μ, μ ∈ M → μ = AtomV "a"⌝%I.

(** The spawned process receives a, takes the first clause, and returns
    ok; the unsafe second clause is never taken. *)
Lemma f_spec p :
  {{{ inv N (∃ M, p ↦ M ∗ only_a M) }}}
    (p, ((rec: "f" := f_core) ())%E)
  {{{ RET (p, AtomV "ok"); True }}}.
Proof.
  iIntros (Φ) "#Hinv HΦ".
  wp_pure (App0 _).
  wp_bind (Recv _).
  iApply (wp_recv _ _ _ _ _ only_a True%I with "Hinv [//] [HΦ]");
    first solve_ndisj.
  iIntros "!>" (M j k w) "%Hm [>%HM _]".
  apply mailbox_match_Some in Hm as [Hlk _].
  assert (w = AtomV "a") as ->.
  { apply HM. by eapply list_elem_of_lookup_2. }
  iModIntro. iSplitR.
  { iNext. iPureIntro. intros μ ?%elem_of_list_delete. by apply HM. }
  (* the [Case] of [f_core] takes the a clause *)
  wp_pures. iModIntro. by iApply "HΦ".
Qed.

(** The main theorem, following the paper derivation: the Spawn rule
    with the view shift allocating the invariant, then Send under the
    invariant. *)
Lemma main_spec i :
  {{{ True }}} (i, prog) {{{ RET (i, AtomV "a"); True }}}.
Proof.
  iIntros (Φ) "_ HΦ".
  rewrite /prog.
  wp_let.
  wp_bind (Spawn _).
  iApply (wp_spawn_split _ _ _ _ _ True%I
            (λ p, inv N (∃ M, p ↦ M ∗ only_a M))
            (λ p, inv N (∃ M, p ↦ M ∗ only_a M))
            with "[//] [] [] [HΦ]").
  - (* the view shift: allocate the invariant, duplicate it *)
    iIntros "!>" (p) "[_ Hp]".
    iMod (inv_alloc N _ (∃ M, p ↦ M ∗ only_a M)%I with "[Hp]")
      as "#Hinv".
    { iNext. iExists []. iFrame. iPureIntro.
      intros μ ?%elem_of_nil. done. }
    iModIntro. by iSplit.
  - (* the spawned process: run f *)
    iIntros "!>" (p) "#Hinv".
    iApply (f_spec with "Hinv"). by iIntros "!> _".
  - (* the parent: the let-binding, then the send *)
    iIntros "!>" (p) "#Hinv".
    wp_let.
    iInv N as (M) "[>Hp >%HM]".
    iApply (wp_send with "Hp").
    iIntros "!> Hp".
    iModIntro. iSplitL "Hp".
    { iNext. iExists _. iFrame. iPureIntro.
      intros μ [Hμ|Hμ]%elem_of_app; [by apply HM|].
      apply list_elem_of_singleton in Hμ. by subst. }
    by iApply "HΦ".
Qed.

Print Assumptions main_spec.

End proof.
