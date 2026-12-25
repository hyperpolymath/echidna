(** SPDX-License-Identifier: MPL-2.0
    Copyright (c) 2026 ECHIDNA Project
    Group Theory Examples for ML Training Corpus *)

(* HOL-Algebra groups are carrier-based: the laws hold for members of carrier G,
   not for every value of the element type. Each lemma therefore names the
   carrier membership it needs; without it the statement is false. *)

theory GroupTheory
  imports "HOL-Algebra.Coset"
begin

(* Basic group axioms *)

lemma mul_assoc:
  fixes G (structure)
  assumes "group G" "a \<in> carrier G" "b \<in> carrier G" "c \<in> carrier G"
  shows "(a \<otimes> b) \<otimes> c = a \<otimes> (b \<otimes> c)"
proof -
  interpret group G by fact
  show ?thesis using assms by (simp add: m_assoc)
qed

lemma mul_left_inv:
  fixes G (structure)
  assumes "group G" "a \<in> carrier G"
  shows "inv a \<otimes> a = \<one>"
  using assms by (rule group.l_inv)

lemma mul_right_inv:
  fixes G (structure)
  assumes "group G" "a \<in> carrier G"
  shows "a \<otimes> inv a = \<one>"
  using assms by (rule group.r_inv)

lemma mul_left_id:
  fixes G (structure)
  assumes "group G" "a \<in> carrier G"
  shows "\<one> \<otimes> a = a"
proof -
  interpret group G by fact
  show ?thesis using assms by simp
qed

lemma mul_right_id:
  fixes G (structure)
  assumes "group G" "a \<in> carrier G"
  shows "a \<otimes> \<one> = a"
proof -
  interpret group G by fact
  show ?thesis using assms by simp
qed

(* Subgroup examples: subgroup H G takes H as a set of elements of G *)

lemma subgroup_closure:
  fixes G (structure)
  assumes "subgroup H G" "a \<in> H" "b \<in> H"
  shows "a \<otimes> b \<in> H"
  using assms by (rule subgroup.m_closed)

lemma subgroup_inv:
  fixes G (structure)
  assumes "subgroup H G" "a \<in> H"
  shows "inv a \<in> H"
  using assms by (rule subgroup.m_inv_closed)

lemma subgroup_id:
  fixes G (structure)
  assumes "subgroup H G"
  shows "\<one> \<in> H"
  using assms by (rule subgroup.one_closed)

(* Homomorphism examples *)

lemma hom_map_mul:
  assumes "h \<in> hom G H" "a \<in> carrier G" "b \<in> carrier G"
  shows "h (a \<otimes>\<^bsub>G\<^esub> b) = h a \<otimes>\<^bsub>H\<^esub> h b"
  using assms by (rule hom_mult)

lemma hom_map_id:
  assumes "group G" "group H" "h \<in> hom G H"
  shows "h \<one>\<^bsub>G\<^esub> = \<one>\<^bsub>H\<^esub>"
proof -
  interpret group_hom G H h
    using assms by (simp add: group_hom_def group_hom_axioms_def)
  show ?thesis by (rule hom_one)
qed

(* Power examples *)

lemma pow_add:
  fixes G (structure) and m n :: nat
  assumes "group G" "a \<in> carrier G"
  shows "a [^] (m + n) = a [^] m \<otimes> a [^] n"
proof -
  interpret group G by fact
  show ?thesis using assms by (simp add: nat_pow_mult)
qed

lemma pow_zero:
  fixes G (structure)
  assumes "group G"
  shows "a [^] (0::nat) = \<one>"
proof -
  interpret group G by fact
  show ?thesis by simp
qed

lemma pow_one:
  fixes G (structure)
  assumes "group G" "a \<in> carrier G"
  shows "a [^] (1::nat) = a"
proof -
  interpret group G by fact
  show ?thesis using assms by simp
qed

(* Commutator examples *)

definition commutator :: "('a, 'b) monoid_scheme \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" where
  "commutator G a b = inv\<^bsub>G\<^esub> a \<otimes>\<^bsub>G\<^esub> inv\<^bsub>G\<^esub> b \<otimes>\<^bsub>G\<^esub> a \<otimes>\<^bsub>G\<^esub> b"

lemma commutator_inverse:
  fixes G (structure)
  assumes "group G" and a: "a \<in> carrier G" and b: "b \<in> carrier G"
  shows "commutator G a b \<otimes> commutator G b a = \<one>"
proof -
  interpret group G by fact
  have cancel: "x \<otimes> (inv x \<otimes> y) = y" "inv x \<otimes> (x \<otimes> y) = y"
    if "x \<in> carrier G" "y \<in> carrier G" for x y
    using that by (simp_all add: m_assoc [symmetric])
  show ?thesis
    using a b by (simp add: commutator_def m_assoc cancel)
qed

(* Center examples *)

definition center :: "('a, 'b) monoid_scheme \<Rightarrow> 'a set" where
  "center G = {x \<in> carrier G. \<forall>y \<in> carrier G. x \<otimes>\<^bsub>G\<^esub> y = y \<otimes>\<^bsub>G\<^esub> x}"

lemma center_closed:
  fixes G (structure)
  assumes "group G" and a: "a \<in> center G" and b: "b \<in> center G"
  shows "a \<otimes> b \<in> center G"
proof -
  interpret group G by fact
  have ac: "a \<in> carrier G" and bc: "b \<in> carrier G"
    using a b by (simp_all add: center_def)
  have "(a \<otimes> b) \<otimes> x = x \<otimes> (a \<otimes> b)" if x: "x \<in> carrier G" for x
  proof -
    have "(a \<otimes> b) \<otimes> x = a \<otimes> (b \<otimes> x)" using ac bc x by (simp add: m_assoc)
    also have "\<dots> = a \<otimes> (x \<otimes> b)" using b x by (simp add: center_def)
    also have "\<dots> = (a \<otimes> x) \<otimes> b" using ac bc x by (simp add: m_assoc)
    also have "\<dots> = (x \<otimes> a) \<otimes> b" using a x by (simp add: center_def)
    also have "\<dots> = x \<otimes> (a \<otimes> b)" using ac bc x by (simp add: m_assoc)
    finally show ?thesis .
  qed
  then show ?thesis using ac bc by (simp add: center_def)
qed

(* Normal subgroup examples *)

lemma normal_conjugate:
  fixes G (structure)
  assumes "N \<lhd> G" "g \<in> carrier G" "n \<in> N"
  shows "g \<otimes> n \<otimes> inv g \<in> N"
  using assms by (rule normal.inv_op_closed2)

(* Quotient group examples: left cosets agree exactly when inv a * b is in N *)

lemma quotient_well_defined:
  fixes G (structure)
  assumes "N \<lhd> G" and a: "a \<in> carrier G" and b: "b \<in> carrier G"
  shows "(a <# N = b <# N) = (inv a \<otimes> b \<in> N)"
proof -
  interpret normal N G by fact
  have sub: "subgroup N G" by (rule subgroup_axioms)
  show ?thesis
  proof
    assume eq: "a <# N = b <# N"
    have "b \<otimes> \<one> \<in> b <# N"
      unfolding l_coset_def using subgroup.one_closed [OF sub] by blast
    then have "b \<in> a <# N" using eq b by simp
    then obtain n where n: "n \<in> N" "b = a \<otimes> n"
      unfolding l_coset_def by blast
    then have "n \<in> carrier G" using subgroup.mem_carrier [OF sub] by blast
    then have "inv a \<otimes> b = n" using a n by (simp add: m_assoc [symmetric])
    then show "inv a \<otimes> b \<in> N" using n by simp
  next
    assume mem: "inv a \<otimes> b \<in> N"
    have "b = a \<otimes> (inv a \<otimes> b)" using a b by (simp add: m_assoc [symmetric])
    then have "b \<in> a <# N" unfolding l_coset_def using mem by blast
    then show "a <# N = b <# N" using a sub by (rule l_repr_independence)
  qed
qed

(* Direct product examples *)

lemma prod_group_mul:
  "(a, c) \<otimes>\<^bsub>G \<times>\<times> H\<^esub> (b, d) = (a \<otimes>\<^bsub>G\<^esub> b, c \<otimes>\<^bsub>H\<^esub> d)"
  by (rule mult_DirProd)

lemma prod_group_inv:
  assumes "group G" "group H" "a \<in> carrier G" "c \<in> carrier H"
  shows "inv\<^bsub>G \<times>\<times> H\<^esub> (a, c) = (inv\<^bsub>G\<^esub> a, inv\<^bsub>H\<^esub> c)"
  using assms by (rule inv_DirProd)

lemma prod_group_id:
  "\<one>\<^bsub>G \<times>\<times> H\<^esub> = (\<one>\<^bsub>G\<^esub>, \<one>\<^bsub>H\<^esub>)"
  by (rule one_DirProd)

end
