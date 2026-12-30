import R5SeriesFigureZeroRead

/-! 指标层的同根幂式也可由原有的单出口切点读回。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Zero
open R5Translator (EqualRank)
open Affine (num num_take)
open BTBMS (Forest)
variable {K i j : ℕ} {p q t s : Data}

theorem pack_word (a : Roof K j 0 p) (q : Data) :
    (pack j 0 p q).1 = p.1.take (j+2) ++ (q.1.drop 2).map Nat.succ := by
  have e : (fun n => n+4-3) = Nat.succ := by funext n;omega
  rw [pack,Affine.step,a.base,e]

theorem three (a : Roof K j 0 p) (b : Index K q) (h : q.2 < p.2) :
    p.1.take (j+2) ++ [3] ≤ (pack j 0 p q).1 := by
  obtain ⟨t,e⟩ := first (small a b h)
  rw [pack_word a,e,List.map_cons]
  exact le_of_not_gt (List.IsPrefix.le (show p.1.take (j+2) ++ [3] <+:
    p.1.take (j+2) ++ Nat.succ 2 :: t.map Nat.succ from ⟨_,by rw [List.append_assoc];rfl⟩))

theorem drop (a : Roof K j 0 p) (b : Index K q) (h : q.2 < p.2) :
    pullY j (pack j 0 p q).1 p.1 = q.1 := by
  have w := prefix_len a
  have eq : q.1.take 2 = p.1.take 2 := by
    rw [(lower (small a b h)).2.2.1,(lower (short_good a.good)).2.2.1]
  have z := a.first_num
  have g : (fun a => a+3-num p.1 (j+2)) ∘ (fun a => a+num p.1 (j+2)-3) = id := by
    funext a;simp only [Function.comp_apply,id_eq];omega
  rw [pullY,pack,Affine.step,List.take_append_of_le_length (by omega : 2 ≤ (p.1.take (j+2)).length),
    List.take_take,min_eq_left (by omega),← eq,List.drop_append_of_le_length w.ge,
    List.drop_eq_nil_of_le w.le,List.nil_append,List.map_map,g,List.map_id,List.take_append_drop]

theorem read_pack (a : Roof K j 0 p) (b : Index K q) (h : q.2 < p.2) :
    let s := pack j 0 p q
    indexY s.1 = j ∧ indexB s.2 = j ∧ roofY s.1 j = p ∧ roofB s.2 j = p ∧
      pullY j s.1 p.1 = q.1 ∧ pullB j 0 s.2 = q.2 ∧
        s.1.length = j+q.1.length ∧ width s = j+width q := by
  let s := pack j 0 p q
  obtain ⟨f,m⟩ := raised a b h
  have w : Image K j p (whole j p q) := ⟨_,b,h,rfl⟩
  have t : Image K j p (whole j p s) := ⟨_,f,m,rfl⟩
  have z : (whole j p s).1 = s.1 := by
    rw [whole,enterY,if_neg (three a b h).not_gt]
  have e := (t.window a).indices (t.spec a).1
  have l := (t.window a).front
  rw [z] at e l
  refine ⟨e.1,((w.window a).indices (w.spec a).1).2,roof_y (s:=s) a l,
    roof_b a ((w.window a).before (w.spec a).1),drop a b h,pull_B a q,?_,width_pack a _⟩
  have v := (lower (small a b h)).1
  rw [pack_word a,List.length_append,prefix_len a,List.length_map,List.length_drop];omega

theorem high (a : Roof K j 0 p) (b : Index K q) (h : q.2 < p.2) :
    (whole j p (pack j 0 p q)).1 = (pack j 0 p q).1 := by
  rw [whole,enterY,if_neg (three a b h).not_gt]

end R5Series.Figure.Gate.Zero
