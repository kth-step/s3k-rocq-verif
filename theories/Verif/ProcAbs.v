From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util proc.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Abs Gen.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Abstraction of process control blocks

The registers and the state flags are words in both the specification and the
implementation, and are kept as they are. The trap state ([types_proc_t_trap],
for the exception handling extension) and the stored identifier
([types_proc_t_pid]) have no counterpart in the specification. *)

(** ** PMP configuration

The implementation stores the configuration bytes of the eight PMP entries in
one word, entry [i] in byte [i]; the specification stores them with the
addresses, one [pmpconf_t] per entry. *)

Definition pmp_cfg_byte (cfg : int64) (i : nat) : byte :=
  int64_to_byte (Int64.shru cfg (Int64.repr (8 * Z.of_nat i)%Z)).

Definition pmp_abs (p : Types_pmp_t) : pmp_t :=
  imap (fun i a => {| wpmp_conf := pmp_cfg_byte p.(types_pmp_t_cfg) i; wpmp_addr := a |})
    p.(types_pmp_t_addr).

Lemma pmp_abs_length p : length (pmp_abs p) = length p.(types_pmp_t_addr).
Proof. apply length_imap. Qed.

Lemma pmp_abs_lookup p i :
  pmp_abs p !! i =
  (fun a => {| wpmp_conf := pmp_cfg_byte p.(types_pmp_t_cfg) i; wpmp_addr := a |})
    <$> p.(types_pmp_t_addr) !! i.
Proof. unfold pmp_abs. by setoid_rewrite list_lookup_imap. Qed.

(** ** Processes *)

Definition proc_abs (p : Types_proc_t) : proc_t := {|
  pregs := p.(types_proc_t_regs);
  ppmp := pmp_abs p.(types_proc_t_pmp);
  pstate := p.(types_proc_t_state);
|}.

(** Projections of [proc_abs], e.g. [proc_abs_pregs], and its updates, e.g.
[proc_abs_set_types_proc_t_trap : proc_abs (p <| types_proc_t_trap := v |>) = proc_abs p]. *)
Elpi Barocq.abs "proc_abs".
