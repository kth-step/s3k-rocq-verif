From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word.

Local Open Scope option_monad_scope.
(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * The handler as the top-level theorems state it

Shared by the refinement proofs ([TopRefine.v], and [Vessel/Proofs]).

** The glue code

The glue code [trap.S] releases the caller after the handler, when the next
process differs from the caller (VERIFICATION.md, § Trusted base). *)

Definition proc_release (kb : Types_kstate) (pid : int64) : option Types_kstate :=
  let* st := Proc_get_state kb pid in
  Proc_set_state kb pid (Int64.and st (Int64.not Proc_proc_STATE_ACQUIRED)).

Definition syscall_step (kb : Types_kstate) : option Types_kstate :=
  let p := kb.(types_kstate_active_pid) in
  let* kb' := Syscall_handler kb in
  if Int64.eq kb'.(types_kstate_active_pid) p then ret kb' else proc_release kb' p.

(** ** Syscall numbers

The implementation numbers syscalls by the constructors of [Syscall_syscall],
the specification by [exec_syscall_decode]. [decode_of c] is the
specification's decoding of the number of [c]. *)

Definition decode_of (c : Syscall_syscall) : systemcall_enum :=
  exec_syscall_decode (Int64.repr (Syscall_syscall_to_Z c)).

(** Every number below the code of [Syscall_Syscall_max] decodes, to the
syscall with that code: by cases on the number. *)
Lemma Syscall_syscall_of_Z_total z :
  (0 <= z < 28)%Z ->
  exists c, Syscall_syscall_of_Z z = Some c /\ Syscall_syscall_to_Z c = z.
Proof.
  intros Hz. assert (Hn : exists n, z = Z.of_nat n) by (exists (Z.to_nat z); lia).
  destruct Hn as [n ->].
  do 28 (destruct n as [|n]; [eexists; split; reflexivity|]). lia.
Qed.

Lemma decode_spec r c :
  w2n r = Z.to_nat (Syscall_syscall_to_Z c) -> exec_syscall_decode r = decode_of c.
Proof.
  intros H. unfold decode_of, exec_syscall_decode. change int64_to_nat with w2n.
  rewrite H. destruct c; reflexivity.
Qed.

Lemma decode_large r : 28 <= w2n r -> exec_syscall_decode r = SYSCALL_INVALID.
Proof.
  intros H. unfold exec_syscall_decode. change int64_to_nat with w2n.
  destruct (w2n r) as [|n]; [lia|].
  repeat (destruct n as [|n]; [lia|]). reflexivity.
Qed.
