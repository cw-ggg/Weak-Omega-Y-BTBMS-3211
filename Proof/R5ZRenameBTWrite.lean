import R5ZRenameBTAlign

/-! 装回函数给出的实际改写满足对齐关系。 -/
set_option maxHeartbeats 1800000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun

variable {R : Forest → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n : ℕ}
  {cs ds : List Column} {vs : List Forest} {c : Column} {z : Back}


theorem written (b : Safe false s n cs) : Written R s n cs := by
  induction b with
  | nil =>
    intro t f _ z _ _ vs w
    cases w;exact ⟨[],.nil,fun _ => rfl⟩
  | @keep s n c cs g l _ _ ir it =>
    rintro t f a z rfl i vs w
    rw [read_cons,g] at w ⊢
    obtain ⟨xs,ys,rfl,x,y⟩ := split w
    obtain ⟨es,rfl,m,u,k,v⟩ := wrote_row a rfl i l ir x
    obtain ⟨ds,w,e⟩ := it (a.push _) (by simp) i.push y
    rw [trigger_false] at g
    have p := m.low;rw [g] at p
    refine ⟨_ , .keep es g p u k w,?_⟩
    intro us
    unfold R5ZZoneBTRun.row at v
    rw [List.length_append,List.length_singleton] at e
    simp only [List.map_append,List.append_assoc,write_keep,v,Option.bind_eq_bind,Option.bind_some,e]
    rfl
  | @gap s n c cs p g l inv safe ih =>
    rintro t f a z rfl i vs w
    obtain rfl := port_iff.mp (by rw [← trigger_false];exact g : port c = some p)
    rw [read_cons,g] at w ⊢
    cases w with
    | @cons _ v _ vs x y =>
      obtain ⟨rel,⟨bs,k⟩⟩ := x
      obtain ⟨ws⟩ := v;change ws = _ at k;subst ws
      obtain ⟨as,r⟩ : ∃ as, value s.length p cs = .node ([]::as) := by rw [value_eq];exact ⟨_,rfl⟩
      change R (value s.length p cs) (.node ([]::bs)) at rel
      rw [r] at rel
      change paintAll s.length p (value s.length p cs).cols = bare p :: segment p cs at inv
      rw [r] at inv
      have d : paintAll s.length p as = segment p cs := (List.cons.inj inv).2
      have ll : (bare p :: segment p cs).length = as.length+1 := by rw [← d,paintAll];simp
      have lk := a.skip (bare p :: segment p cs).length (bs.length+1)
      obtain ⟨ds,m,b⟩ := ih lk rfl (i.skip _) y
      have e := shifted_exit lk (l.append _) (exit_drop p cs) safe m.same
      rw [ll] at m
      refine ⟨bare (f p) :: (paintAll t.length (f p) bs ++ ds),?_,?_⟩
      · have u := Align.gap l rel (exit_drop p cs) e m
        rw [d,segment,List.takeWhile_append_dropWhile] at u;exact u
      have keyeq := i.get (a.live l);rw [a.key l] at keyeq
      intro us
      rw [show (skip t (bs.length+1)).length = t.length+(bs.length+1) by simp [skip],List.length_cons] at b
      simp only [List.map_cons,List.cons_append,write_gap,keyeq,plain,put_nil,Tree.cols,paintAll,
        List.length_map,List.length_cons,b,Option.bind_eq_bind,Option.bind_some]
      rfl

theorem align_changed {x y : Forest} (u : Regular x) (h : Changed x vs y)
    (r : List.Forall₂ R (values x) vs) : Align R [some 0] [some 0] id 1 x.cols y.cols := by
  have p := positive y;rw [h.values] at p
  have g : Paired R (read false [some 0] 1 x.cols).2 vs := by
    rw [values,zones_eq] at r
    change List.Forall₂ R ((read false [some 0] 1 x.cols).2.map Layer.val) vs at r
    generalize (read false [some 0] 1 x.cols).2 = ws at *
    clear h
    induction ws generalizing vs with
    | nil => cases r;exact .nil
    | cons w ws ih =>
      cases r with
      | cons l t => exact .cons ⟨l,p _ (.head _)⟩ (ih (fun _ m => p _ (.tail _ m)) t)
  have i : Inverse [some 0] [0] := empty_inverse.push
  obtain ⟨ds,m,b⟩ := written u root_link rfl i g
  specialize b []
  rw [List.append_nil,List.length_singleton] at b
  have e := h.run
  rw [replace,zones_eq,install,if_neg (by decide),write_keep] at e
  change (finish ((write [0] 1 (read false [some 0] 1 x.cols).1 (vs.map plain)).bind
    (fun q => some ([]::q.1,q.2)))).map dropBase = some y at e
  rw [b] at e
  obtain rfl := Option.some.inj e;exact m

end R5ZRenameBT
