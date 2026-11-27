From MailLang Require Export lang.
From iris.prelude Require Import options.

(** * MailLang: notation.

    As close to HeapLang's notation as the language allows.  The
    correspondence, and the deviations forced by MailLang's features:

      HeapLang                      MailLang
      #l                            #a           (atoms; pids via coercion)
      rec: f x := e                 rec: f x := e  (unary recursive closures)
      —                             rec: f := e  (nullary recursive closures)
      λ: x, e                       λ: x, e      (anonymous self-name)
      f v                           f v          (application, via coercion)
      —                             f ()         (nullary application)
      let: x := e1 in e2            let: x := e1 in e2  (both a beta redex)
      e1 ;; e2                      e1 ;; e2     (let with anonymous binder)
      match: e with … end           case: e of [ p -> e ; … ] end
      Fork e                        Spawn e      (argument evaluates to a fun)
      —                             e1 ! e2      (send)
      —                             tryrec: ps / recv: ps

    Binders are stdpp [binder]s: strings coerce to named binders, [<>]
    is the anonymous binder.  Clause lists are ordinary Coq lists in
    brackets (Rocq 9 dropped recursive notations with multi-variable
    chunks); a clause is [p -> e], the Erlang arrow (HeapLang's [=>] is
    unusable: a term-level [=>] notation breaks Ltac match parsing). *)

Coercion Val : val >-> expr.
Coercion Var : string >-> expr.
Coercion PidV : pid >-> val.
Coercion App : expr >-> Funclass.

(** Atoms: [#"ok"] is the atom ok. *)
Notation "# a" := (AtomV a%string) (at level 8, format "# a").

(** Recursive functions (nullary and unary), lambdas, and nullary
    application [e ()]. *)
Notation "'rec:' f := e" := (FunV0 f%binder e%E)
  (at level 200, f at level 1, e at level 200,
   format "'[' 'rec:'  f  :=  '/  ' e ']'") : val_scope.
Notation "'rec:' f := e" := (Val (FunV0 f%binder e%E))
  (at level 200, f at level 1, e at level 200,
   format "'[' 'rec:'  f  :=  '/  ' e ']'") : expr_scope.
Notation "'rec:' f x := e" := (FunV f%binder x%binder e%E)
  (at level 200, f, x at level 1, e at level 200,
   format "'[' 'rec:'  f  x  :=  '/  ' e ']'") : val_scope.
Notation "'rec:' f x := e" := (Val (FunV f%binder x%binder e%E))
  (at level 200, f, x at level 1, e at level 200,
   format "'[' 'rec:'  f  x  :=  '/  ' e ']'") : expr_scope.
Notation "λ: x , e" := (FunV BAnon x%binder e%E)
  (at level 200, x at level 1, e at level 200,
   format "'[' 'λ:'  x ,  '/  ' e ']'") : val_scope.
Notation "λ: x , e" := (Val (FunV BAnon x%binder e%E))
  (at level 200, x at level 1, e at level 200,
   format "'[' 'λ:'  x ,  '/  ' e ']'") : expr_scope.
Notation "e '()'" := (App0 e%E)
  (at level 8, format "e '()'") : expr_scope.

(** Let and sequencing: beta redexes of an anonymous function. *)
Notation "'let:' x := e1 'in' e2" :=
  (App (Val (FunV BAnon x%binder e2%E)) e1%E)
  (at level 200, x at level 1, e1, e2 at level 200,
   format "'[' 'let:'  x  :=  '[' e1 ']'  'in'  '/' e2 ']'") : expr_scope.
Notation "e1 ;; e2" := (App (Val (FunV BAnon BAnon e2%E)) e1%E)
  (at level 100, e2 at level 200,
   format "'[' '[hv' '[' e1 ']'  ;;  ']' '/' e2 ']'") : expr_scope.

(** Send, Erlang style. *)
Notation "e1 ! e2" := (Send e1%E e2%E)
  (at level 80, right associativity) : expr_scope.

(** Patterns: [#a] is an atom pattern, a bare string a variable
    pattern. *)
Declare Scope pat_scope.
Delimit Scope pat_scope with pat.
Bind Scope pat_scope with pat.
Coercion PatVar : string >-> pat.
Notation "# a" := (PatAtom a%string) (at level 8) : pat_scope.
(** Pattern lists: typed brackets (same grammar as the stdlib list
    notation), so that the [PatVar] coercion fires on bare strings. *)
Notation "[ p ]" := (@cons pat p%pat nil) : pat_scope.
Notation "[ p1 ; p2 ; .. ; pn ]" :=
  (@cons pat p1%pat (@cons pat p2%pat .. (@cons pat pn%pat nil) ..))
  : pat_scope.

(** Clauses: [p -> e], the Erlang arrow. *)
Declare Scope branch_scope.
Delimit Scope branch_scope with br.
Notation "p -> e" := (@pair pat expr p%pat e%E)
  (at level 99, e at level 200, right associativity) : branch_scope.
Notation "[ b ]" := (@cons (pat * expr) b%br nil) : branch_scope.
Notation "[ b1 ; b2 ; .. ; bn ]" :=
  (@cons (pat * expr) b1%br
     (@cons (pat * expr) b2%br .. (@cons (pat * expr) bn%br nil) ..))
  : branch_scope.

(** case: e of [ p1 -> e1 ; .. ; pn -> en ] end *)
Notation "'case:' e 'of' brs 'end'" := (Case e%E brs%br)
  (at level 200, e at level 200, brs at level 200,
   format "'[hv' 'case:'  e  'of'  '/  ' brs  '/' 'end' ']'") : expr_scope.
(** HeapLang spelling, accepted on input. *)
Notation "'match:' e 'with' brs 'end'" := (Case e%E brs%br)
  (at level 200, e at level 200, brs at level 200, only parsing)
  : expr_scope.

(** The receive attempt and the derived blocking receive (the thesis
    writes the latter rec(p̄at); [rec:] is taken by functions). *)
Notation "'tryrec:' ps" := (TryRec ps%pat)
  (at level 10, ps at level 0) : expr_scope.
Notation "'recv:' ps" := (Recv ps%pat)
  (at level 10, ps at level 0) : expr_scope.
