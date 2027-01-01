import R5ZFeeForestWindow
/-! 在发出者、镜像及第二条记录上直接检查公用性。共同前缀无需保持树的出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}

theorem pair (a : records A i = entry u ground :: entry k h :: T) :
    A h k i ∧ ground < h ∧ k < u := by
  have t := (has (entry k h)).mp (by rw [a];simp)
  have b : A ground u i := ((has (entry u ground)).mp (by rw [a];simp)).bit
  have z := Outer.sorted A i
  rw [a] at z
  have y : k < u := (Prod.Lex.lt_iff.mp ((List.pairwise_cons.mp z).1 _ List.mem_cons_self)).resolve_right
    fun e => e.2.not_ge (ground_le (Table.valid t.bit))
  exact ⟨t.bit,t.later y b,y⟩

theorem public_second (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 i) : OpenSecond A u i := by
  intro k h T a l
  obtain ⟨b,g,_⟩ := pair a
  have t := s.second_floor o b g
  have y := Table.trans s.second.bit z public_lt.le
  have c := Table.lower b ((Table.localize (g:=secondRow) b (show 1 ≤ k by omega) t).mpr y) t
  exact s.second_public o z c l

theorem mirror_site (o : A.Ordered) (p : Issuer A f m h) (t : after A f < limit f m h)
    (r : records A u = mirror f m h) : ∃ v, Copy A f m h u v := by
  have a := ((mirror_iff p).mp r).choose_spec.1
  have b : A (raisedOne m h) m u := ((has (entry m (raisedOne m h))).mp (by rw [r];simp [mirror])).bit
  have l := a.direct.1.left
  have w := raw_ranges o t
  have y := (w.end_le (Table.bound p.last.paid.1)).1
  have c : u < rawStop A f m h := lt_of_not_ge fun e =>
    (raw_before t (e.trans_lt (Table.bound b))).not_ge (reaches_mirror o p a.lowChild.bit b y e)
  obtain ⟨x,v,j,k,z⟩ := w.inside l c
  have d := (w.range j).1
  obtain rfl := k.eq_or_lt.resolve_right fun e =>
    (record_above_root ((d.span _).mpr ⟨e,z⟩)).ne (d.starts.trans r.symm)
  exact ⟨v,p,t,j⟩

theorem direct_prefix (w : A.Same B n) (k : i < n) (p : Direct A u i) : Direct B u i :=
  ⟨⟨_,(w k).mp p.1.choose_spec⟩,fun ⦃_⦄ b => p.2 ⟨_,(w k).mpr b.choose_spec⟩⟩

theorem strict_prefix (w : A.Same B n) (a : n ≤ A.n) (b : n ≤ B.n) (l : f+2 < n)
    (m : ℕ) (h : Addr) : after A f < limit f m h ↔ after B f < limit f m h := by
  rw [test_two (l.trans_le a),test_two (l.trans_le b),records_before w l,
    records_before w (show f+1 < n by omega)]

theorem prefix_second (w : A.Same B n) (a : n ≤ A.n) (b : n ≤ B.n)
    (o : A.Ordered) (r : B.Ordered) (e : Inactive A) (l : i < n)
    (p : Site B m u v) (y : ¬ publicAt B m) (t : Direct B u i) : OpenSecond B u i := by
  obtain ⟨f,h,c⟩ := p
  have f0 := c.first r
  have m0 := c.source.direct.1.left
  have x := t.1.left
  have g := issuer_before w.symm (by omega : f < n) c.source
  have j := (strict_prefix w a b (by omega : f+2 < n) m h).mpr c.strict
  obtain ⟨z,d⟩ := mirror_site o g j ((records_before w (x.trans l)).trans (c.range r).starts)
  have m1 : ¬ publicAt A m := by rw [publicAt,w (show m < n by omega)];exact y
  have t0 := direct_prefix w.symm l t
  have v0 := (((d.range o).span _).mp t0.1).2
  intro k h T eq k0
  exact (w ((pair eq).2.2.trans (x.trans l))).mp (e d.site m1 t0 v0 ((records_before w l).trans eq) k0)

theorem prefix_last (w : A.Same B n) (a : n ≤ A.n) (b : B.n = n+1)
    (o : A.Ordered) (r : B.Ordered) (s : Anchors B) (e : Inactive A) (z : B publicRow 2 n) :
    Inactive B := by
  intro m u v i p y t _
  have l := Table.bound t.1.choose_spec
  rcases (show i ≤ n by omega).eq_or_lt with rfl|l
  · exact public_second s r z
  exact prefix_second w a (by omega) o r e l p y t
end
end R5Z.Fee.Pieces.Forest.Active
