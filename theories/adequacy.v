From iris.proofmode Require Import proofmode.
From iris.program_logic Require Export weakestpre adequacy.
From MailLang Require Import lifting notation proofmode proof.
From iris.prelude Require Import options.

(** * MailLang: adequacy.

    Closing the loop: a WP proved against the mailbox ghost state yields
    a safety statement about the operational semantics alone
    ([adequate NotStuck e σ φ] contains, among other things, that no
    process in any reachable configuration is stuck). *)

Class mailGpreS Σ := MailGpreS {
  #[global] mailGpreS_iris :: invGpreS Σ;
  #[global] mailGpreS_mb :: gen_heapGpreS pid (list val) Σ;
}.

Definition mailΣ : gFunctors :=
  #[invΣ; gen_heapΣ pid (list val)].
Global Instance subG_mailGpreS {Σ} : subG mailΣ Σ → mailGpreS Σ.
Proof. solve_inG. Qed.

Lemma mail_adequacy Σ `{!mailGpreS Σ} s e σ φ :
  (∀ `{!mailGS Σ}, ⊢ WP e @ s; ⊤ {{ v, ⌜φ v⌝ }}) →
  adequate s e σ (λ v _, φ v).
Proof.
  intros Hwp.
  apply adequate_alt; intros t2 σ2 [n [κs ?]]%erased_steps_nsteps.
  eapply (wp_strong_adequacy_gen HasLc Σ _ s)
    with (num_laters_per_step := λ _, 0); [|done].
  iIntros (Hinv).
  iMod (gen_heap_init σ.(mailboxes)) as (?) "[Hh _]".
  iPoseProof (Hwp (MailGS _ _ Hinv _)) as "Hwp".
  iModIntro.
  iExists (λ σ _ κs _, gen_heap_interp σ.(mailboxes))%I,
    [(λ v, ⌜φ v⌝%I)], (λ _, True)%I, _ => /=.
  iFrame "Hh".
  iSplitL "Hwp".
  { iSplitL "Hwp"; [iExact "Hwp"|done]. }
  iIntros (es' t2' -> ? ?) "_ H _".
  iApply fupd_mask_intro_discard; [done|]. iSplit; [|done].
  iDestruct (big_sepL2_cons_inv_r with "H") as (e' ? ->) "[Hwp' H]".
  iDestruct (big_sepL2_nil_inv_r with "H") as %->.
  iIntros (v2 t2'' [= -> <-]). by rewrite language.to_of_val.
Qed.

(** The closed safety theorem for the running example: started as any
    process in any state, no execution of [prog] gets stuck — in
    particular, the spawned process never executes [err ! X]. *)
Corollary prog_safe i σ :
  adequate NotStuck (i, prog) σ (λ _ _, True).
Proof.
  apply (mail_adequacy mailΣ).
  iIntros (?). iApply main_spec; [done|]. by iIntros "!> _".
Qed.
