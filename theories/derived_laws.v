From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
From MailLang Require Export proofmode.
From iris.prelude Require Import options.

(** * MailLang: derived laws (the analogue of HeapLang's
      [derived_laws.v]).

    The rules of the Rules chapter as lemmas.  Val, Bind, Frame, Csq,
    Pure, Inv-Alloc, and Inv are the generic Iris theorems ([wp_value],
    [wp_bind], [wp_frame_l/r], [wp_wand], [inv_alloc], and invariant
    access via the [Atomic] instances of lifting.v); Spawn, Send, and
    TryRec are the primitive rules of lifting.v.  Derived here:

      App0   — [wp_app0']
      App    — [wp_app']
      Let    — [wp_let']         (let is a beta redex; special case of App)
      Case   — [wp_case']
      Spawn  — [wp_spawn_split]  (the premise-splitting form)
      Recv   — [wp_recv]         (blocking receive, by Löb induction) *)

Section derived.
Context `{!mailGS_gen hlc Σ}.
Implicit Types Φ : pval → iProp Σ.
Implicit Types i j p : pid.
Implicit Types M : list val.

(** App0: {P} e[v/f] {Q} entails {P} v() {Q} for v = fun f() -> e end. *)
Lemma wp_app0' s E i f (e : expr) Φ :
  ▷ WP (i, subst' f (FunV0 f e) e) @ s; E {{ Φ }} -∗
  WP (i, App0 (Val (FunV0 f e))) @ s; E {{ Φ }}.
Proof. iIntros "H". wp_pure (App0 _). done. Qed.

(** App: {P} e[v/f][w/X] {Q} entails {P} v(w) {Q} for
    v = fun f(X) -> e end. *)
Lemma wp_app' s E i f x (e : expr) (v : val) Φ :
  ▷ WP (i, subst' x v (subst' f (FunV f x e) e)) @ s; E {{ Φ }} -∗
  WP (i, App (Val (FunV f x e)) (Val v)) @ s; E {{ Φ }}.
Proof. iIntros "H". wp_pure (App _ _). done. Qed.

(** Let: {P} e[v/X] {Q} entails {P} let X = v in e {Q}.  The derived
    [Let] is the beta redex [(λ: X, e) v]; its anonymous self-name
    makes [subst'] on it the identity, so this is [wp_app']. *)
Lemma wp_let' s E i x (v : val) (e : expr) Φ :
  ▷ WP (i, subst x v e) @ s; E {{ Φ }} -∗
  WP (i, Let x (Val v) e) @ s; E {{ Φ }}.
Proof. iIntros "H". wp_pure (App _ _). done. Qed.

(** Case: follow the first clause whose pattern matches, with the
    binding substitution applied ([case_match] computes branch and
    application in one go). *)
Lemma wp_case' s E i (v : val) brs (e : expr) Φ :
  case_match brs v = Some e →
  ▷ WP (i, e) @ s; E {{ Φ }} -∗
  WP (i, Case (Val v) brs) @ s; E {{ Φ }}.
Proof. iIntros (He) "H". wp_pure (Case _ _); [exact He|done]. Qed.

(** Spawn, in the premise-splitting form of the Rules chapter, for an
    evaluated nullary closure v = fun f() -> e end:
      ∀p. P ∗ p ↦ []  ⤳  P1(p) ∗ P2(p)
      ∀p. {P1(p)} (p, v()) {True}
      ------------------------------------
      {P} (i, spawn(v)) {p. P2(p)}                                   *)
Lemma wp_spawn_split s E i f (e : expr) (P : iProp Σ)
    (P1 P2 : pid → iProp Σ) Φ :
  P -∗
  ▷ (∀ p, P ∗ p ↦ [] ={E}=∗ P1 p ∗ P2 p) -∗
  ▷ (∀ p, P1 p -∗
       WP (p, App0 (Val (FunV0 f e))) @ s; ⊤ {{ _, True }}) -∗
  ▷ (∀ p, P2 p -∗ Φ (i, PidV p)) -∗
  WP (i, Spawn (Val (FunV0 f e))) @ s; E {{ Φ }}.
Proof.
  iIntros "HP Hvs Hwp HΦ".
  iApply wp_spawn.
  iIntros "!>" (p) "Hp".
  iMod ("Hvs" with "[$HP $Hp]") as "[HP1 HP2]".
  iModIntro. iSplitL "Hwp HP1".
  - by iApply "Hwp".
  - by iApply "HΦ".
Qed.

(** Recv, the derived rule for the blocking receive:

      inv N (∃m̄. i ↦ m̄ ∗ I m̄)
      ∀m̄ j k w. match(m̄, p̄at) = Some(j,k,w) ⇒
                I m̄ ∗ P  ⤳  I (m̄ ∖ k) ∗ Q w
      ------------------------------------------
      {P} (i, recv(p̄at)) {w. Q w}

    Proved by Löb induction over the busy-wait loop: the invariant is
    opened once per iteration around the atomic [tryrec]; a failed
    attempt returns [none], takes the [none] clause, restores the
    invariant unchanged, keeps P, and loops; a successful attempt
    returns [{ok, w}], takes the [{ok, X}] clause, and fires the view
    shift, the only place where P is given up. *)
Lemma wp_recv N s E i ps (I : list val → iProp Σ) (P : iProp Σ) Φ :
  ↑N ⊆ E →
  inv N (∃ M, i ↦ M ∗ I M) -∗
  P -∗
  ▷ (∀ M (j k : nat) (w : val),
       ⌜mailbox_match M ps = Some (j, k, w)⌝ -∗
       ▷ I M ∗ P ={E ∖ ↑N}=∗ ▷ I (delete k M) ∗ Φ (i, w)) -∗
  WP (i, Recv ps) @ s; E {{ Φ }}.
Proof.
  iIntros (?) "#Hinv HP Hvs".
  iLöb as "IH".
  wp_pure (App0 _).
  wp_bind (TryRec _).
  iInv N as (M) "[>Hp HI]".
  destruct (mailbox_match M ps) as [[[j k] w]|] eqn:Hm.
  - (* success: fire the view shift, take the {ok, X} clause *)
    iApply (wp_tryrec_some with "Hp"); first exact Hm.
    iIntros "!> Hp".
    iMod ("Hvs" with "[//] [$HI $HP]") as "[HI HΦ]".
    iModIntro. iSplitL "Hp HI".
    { iNext. iExists _. iFrame. }
    wp_pure (Case _ _).
    iModIntro. done.
  - (* failure: restore the invariant, keep P, loop *)
    iApply (wp_tryrec_none with "Hp"); first exact Hm.
    iIntros "!> Hp".
    iModIntro. iSplitL "Hp HI".
    { iNext. iExists _. iFrame. }
    wp_pure (Case _ _).
    iApply ("IH" with "HP Hvs").
Qed.

End derived.
