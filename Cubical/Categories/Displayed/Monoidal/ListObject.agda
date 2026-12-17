{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Monoidal.ListObject where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.ListObject
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Instances.TotalCategory.Properties
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Monoidal.Base
open import Cubical.Categories.Displayed.Instances.StructureOver.Base
open import Cubical.Categories.Displayed.Instances.TotalCategory
open import Cubical.Categories.Displayed.Weaken using (weakenᴰ)
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open Functorᴰ

module TensorListObject {M : MonoidalCategory ℓC ℓC'}
  {Cᴰ₀ : Categoryᴰ (MonoidalCategory.C M) ℓCᴰ ℓCᴰ'} (Tᴰ : TensorStrᴰ M Cᴰ₀)
  {ℓX} {X : Type ℓX} {A : X → MonoidalCategory.ob M}
  (Aᴰ : ∀ x → Categoryᴰ.ob[_] Cᴰ₀ (A x))
  where
  private
    module M = MonoidalCategory M
    module Mᴰ where
      Cᴰ = Cᴰ₀
      open TensorStrᴰ Tᴰ public
    module Cᴰ = Fibers Cᴰ₀

  id⊗ₕᴰ-seq : ∀ {x B B' B''} {xᴰ : Cᴰ.ob[ x ]} {Bᴰ B'ᴰ B''ᴰ}
    {f : M.C [ B , B' ]} {g : M.C [ B' , B'' ]}
    (fᴰ : Mᴰ.Cᴰ [ f ][ Bᴰ , B'ᴰ ]) (gᴰ : Mᴰ.Cᴰ [ g ][ B'ᴰ , B''ᴰ ])
    → (Cᴰ.idᴰ {p = xᴰ} Mᴰ.⊗ₕᴰ (fᴰ Cᴰ.⋆ᴰ gᴰ))
      Cᴰ.∫≡ ((Cᴰ.idᴰ Mᴰ.⊗ₕᴰ fᴰ) Cᴰ.⋆ᴰ (Cᴰ.idᴰ Mᴰ.⊗ₕᴰ gᴰ))
  id⊗ₕᴰ-seq {x} {B} {B'} {B''} {xᴰ} {Bᴰ} {B'ᴰ} {B''ᴰ} {f} {g} fᴰ gᴰ =
    cong {B = λ _ → Σ (M.C [ x M.⊗ B , x M.⊗ B'' ])
            (λ e → Mᴰ.Cᴰ [ e ][ xᴰ Mᴰ.⊗ᴰ Bᴰ , xᴰ Mᴰ.⊗ᴰ B''ᴰ ])}
      (λ (k : Σ (M.C [ x , x ]) (λ e → Mᴰ.Cᴰ [ e ][ xᴰ , xᴰ ]))
        → (k .fst M.⊗ₕ (f M.⋆ g)) , (k .snd Mᴰ.⊗ₕᴰ (fᴰ Cᴰ.⋆ᴰ gᴰ)))
      (sym (Cᴰ.⋆IdL (M.id , Cᴰ.idᴰ)))
    ∙ ΣPathP (M.─⊗─ .Functor.F-seq (M.id , f) (M.id , g)
      , Mᴰ.─⊗ᴰ─ .F-seqᴰ (Cᴰ.idᴰ , fᴰ) (Cᴰ.idᴰ , gᴰ))

  Carriersᴰ : Categoryᴰ (LISTALG M A) ℓCᴰ ℓCᴰ'
  Carriersᴰ = weakenᴰ (LISTALGᴰ M A) Mᴰ.Cᴰ

  ListAlgStructureᴰ : StructureOver (∫C Carriersᴰ) (ℓ-max ℓCᴰ' ℓX)
    (ℓ-max (ℓ-max ℓC' ℓCᴰ') ℓX)
  ListAlgStructureᴰ .StructureOver.ob[_] ((B , n , c) , Bᴰ) =
    Mᴰ.Cᴰ [ n ][ Mᴰ.unitᴰ , Bᴰ ] × (∀ x → Mᴰ.Cᴰ [ c x ][ Aᴰ x Mᴰ.⊗ᴰ Bᴰ , Bᴰ ])
  ListAlgStructureᴰ .StructureOver.Hom[_][_,_]
    ((h , _) , hᴰ) (nᴰ , cᴰ) (nᴰ' , cᴰ') =
    ((nᴰ Cᴰ.⋆ᴰ hᴰ) Cᴰ.∫≡ nᴰ')
    × (∀ x → (cᴰ x Cᴰ.⋆ᴰ hᴰ) Cᴰ.∫≡ ((Cᴰ.idᴰ Mᴰ.⊗ₕᴰ hᴰ) Cᴰ.⋆ᴰ cᴰ' x))
  ListAlgStructureᴰ .StructureOver.idᴰ {p = nᴰ , cᴰ} =
    Cᴰ.⋆IdR _
    , λ x → Cᴰ.⋆IdR _
      ∙ sym (Cᴰ.⟨ ΣPathP (M.─⊗─ .Functor.F-id , Mᴰ.─⊗ᴰ─ .F-idᴰ) ⟩⋆⟨⟩
        ∙ Cᴰ.⋆IdL _)
  ListAlgStructureᴰ .StructureOver._⋆ᴰ_ {f = (_ , _) , hᴰ} {g = (_ , _) , kᴰ}
    (pn , pc) (qn , qc) =
    sym (Cᴰ.⋆Assoc _ _ _) ∙ Cᴰ.⟨ pn ⟩⋆⟨⟩ ∙ qn
    , λ x → sym (Cᴰ.⋆Assoc _ _ _)
      ∙ Cᴰ.⟨ pc x ⟩⋆⟨⟩
      ∙ Cᴰ.⋆Assoc _ _ _
      ∙ Cᴰ.⟨⟩⋆⟨ qc x ⟩
      ∙ sym (Cᴰ.⋆Assoc _ _ _)
      ∙ Cᴰ.⟨ sym (id⊗ₕᴰ-seq hᴰ kᴰ) ⟩⋆⟨⟩
  ListAlgStructureᴰ .StructureOver.isPropHomᴰ =
    isProp× (Cᴰ.isSetHom _ _) (isPropΠ λ _ → Cᴰ.isSetHom _ _)

  ListAlgebrasOver : Categoryᴰ (LISTALG M A) _ _
  ListAlgebrasOver = ∫Cᴰ Carriersᴰ (StructureOver→Catᴰ ListAlgStructureᴰ)

  ListObjectᴰ : ListObject M A → Type _
  ListObjectᴰ = Initialᴰ ListAlgebrasOver

  module _ (lo : ListObject M A) where
    private
      module lo = ListObjectNotation lo

    mkListObjectᴰ : (Lᴰ : Cᴰ.ob[ lo.L ])
      (nilᴰ : Mᴰ.Cᴰ [ lo.nil ][ Mᴰ.unitᴰ , Lᴰ ])
      (consᴰ : ∀ x → Mᴰ.Cᴰ [ lo.cons x ][ Aᴰ x Mᴰ.⊗ᴰ Lᴰ , Lᴰ ])
      (foldᴰ : ∀ {B Bᴰ} {n : M.C [ M.unit , B ]}
        {c : ∀ x → M.C [ A x M.⊗ B , B ]}
        → Mᴰ.Cᴰ [ n ][ Mᴰ.unitᴰ , Bᴰ ]
        → (∀ x → Mᴰ.Cᴰ [ c x ][ Aᴰ x Mᴰ.⊗ᴰ Bᴰ , Bᴰ ])
        → Mᴰ.Cᴰ [ lo.fold n c ][ Lᴰ , Bᴰ ])
      (fold-nilᴰ : ∀ {B Bᴰ} {n : M.C [ M.unit , B ]}
        {c : ∀ x → M.C [ A x M.⊗ B , B ]}
        (nᴰ : Mᴰ.Cᴰ [ n ][ Mᴰ.unitᴰ , Bᴰ ])
        (cᴰ : (∀ x → Mᴰ.Cᴰ [ c x ][ Aᴰ x Mᴰ.⊗ᴰ Bᴰ , Bᴰ ]))
        → (nilᴰ Cᴰ.⋆ᴰ foldᴰ nᴰ cᴰ) Cᴰ.∫≡ nᴰ)
      (fold-consᴰ : ∀ {B Bᴰ} {n : M.C [ M.unit , B ]}
        {c : ∀ x → M.C [ A x M.⊗ B , B ]}
        (nᴰ : Mᴰ.Cᴰ [ n ][ Mᴰ.unitᴰ , Bᴰ ])
        (cᴰ : (∀ x → Mᴰ.Cᴰ [ c x ][ Aᴰ x Mᴰ.⊗ᴰ Bᴰ , Bᴰ ]))
        → ∀ x → (consᴰ x Cᴰ.⋆ᴰ foldᴰ nᴰ cᴰ)
          Cᴰ.∫≡ ((Cᴰ.idᴰ Mᴰ.⊗ₕᴰ foldᴰ nᴰ cᴰ) Cᴰ.⋆ᴰ cᴰ x))
      (fold-ηᴰ : ∀ {B Bᴰ} {n : M.C [ M.unit , B ]}
        {c : ∀ x → M.C [ A x M.⊗ B , B ]} {h : M.C [ lo.L , B ]}
        (nᴰ : Mᴰ.Cᴰ [ n ][ Mᴰ.unitᴰ , Bᴰ ])
        (cᴰ : (∀ x → Mᴰ.Cᴰ [ c x ][ Aᴰ x Mᴰ.⊗ᴰ Bᴰ , Bᴰ ]))
        (hᴰ : Mᴰ.Cᴰ [ h ][ Lᴰ , Bᴰ ])
        → (nilᴰ Cᴰ.⋆ᴰ hᴰ) Cᴰ.∫≡ nᴰ
        → (∀ x → (consᴰ x Cᴰ.⋆ᴰ hᴰ) Cᴰ.∫≡ ((Cᴰ.idᴰ Mᴰ.⊗ₕᴰ hᴰ) Cᴰ.⋆ᴰ cᴰ x))
        → hᴰ Cᴰ.∫≡ foldᴰ nᴰ cᴰ)
      → ListObjectᴰ lo
    mkListObjectᴰ Lᴰ nilᴰ consᴰ foldᴰ fold-nilᴰ fold-consᴰ fold-ηᴰ .fst =
      Lᴰ , nilᴰ , consᴰ
    mkListObjectᴰ Lᴰ nilᴰ consᴰ foldᴰ fold-nilᴰ fold-consᴰ fold-ηᴰ .snd .fst =
      tt
    mkListObjectᴰ Lᴰ nilᴰ consᴰ foldᴰ fold-nilᴰ fold-consᴰ fold-ηᴰ .snd .snd
      (B , n , c) (Bᴰ , nᴰ , cᴰ) .isIsoOver.inv _ _ =
      foldᴰ {B} {Bᴰ} {n} {c} nᴰ cᴰ
      , fold-nilᴰ {B} {Bᴰ} {n} {c} nᴰ cᴰ
      , fold-consᴰ {B} {Bᴰ} {n} {c} nᴰ cᴰ
    mkListObjectᴰ Lᴰ nilᴰ consᴰ foldᴰ fold-nilᴰ fold-consᴰ fold-ηᴰ .snd .snd
      _ _ .isIsoOver.rightInv _ _ = refl
    mkListObjectᴰ Lᴰ nilᴰ consᴰ foldᴰ fold-nilᴰ fold-consᴰ fold-ηᴰ .snd .snd
      (B , n , c) (Bᴰ , nᴰ , cᴰ) .isIsoOver.leftInv (h , _) (hᴰ , hnᴰ , hcᴰ) =
      ΣPathPProp (λ _ → isProp× (Cᴰ.isSetHom _ _)
        (isPropΠ λ _ → Cᴰ.isSetHom _ _))
        (Cᴰ.rectify (Cᴰ.≡out
          (sym (fold-ηᴰ {B} {Bᴰ} {n} {c} {h} nᴰ cᴰ hᴰ hnᴰ hcᴰ))))

module _ {M : MonoidalCategory ℓC ℓC'} (Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ')
  {ℓX} {X : Type ℓX} {A : X → MonoidalCategory.ob M}
  (Aᴰ : ∀ x → MonoidalCategoryᴰ.ob[_] Mᴰ (A x))
  where
  open TensorListObject (MonoidalCategoryᴰ.tenstrᴰ Mᴰ) Aᴰ public

module ListObjectᴰNotation {M : MonoidalCategory ℓC ℓC'}
  {Cᴰ₀ : Categoryᴰ (MonoidalCategory.C M) ℓCᴰ ℓCᴰ'} {Tᴰ : TensorStrᴰ M Cᴰ₀}
  {ℓX} {X : Type ℓX} {A : X → MonoidalCategory.ob M}
  {Aᴰ : ∀ x → Categoryᴰ.ob[_] Cᴰ₀ (A x)}
  {lo : ListObject M A} (loᴰ : TensorListObject.ListObjectᴰ Tᴰ Aᴰ lo)
  where
  private
    module M = MonoidalCategory M
    module Mᴰ where
      Cᴰ = Cᴰ₀
      open TensorStrᴰ Tᴰ public
    module Cᴰ = Fibers Cᴰ₀
    module lo = ListObjectNotation lo
    Algs = TensorListObject.ListAlgebrasOver Tᴰ Aᴰ
    module loᴰ = TerminalᴰNotation (Algs ^opᴰ) loᴰ

    foldHomᴰ : ∀ {B Bᴰ} {n : M.C [ M.unit , B ]}
      {c : ∀ x → M.C [ A x M.⊗ B , B ]}
      (nᴰ : Mᴰ.Cᴰ [ n ][ Mᴰ.unitᴰ , Bᴰ ])
      (cᴰ : ∀ x → Mᴰ.Cᴰ [ c x ][ Aᴰ x Mᴰ.⊗ᴰ Bᴰ , Bᴰ ])
      → Algs [ loᴰ.ue.intro {c = B , n , c} tt ][ loᴰ.vertexᴰ
             , (Bᴰ , nᴰ , cᴰ) ]
    foldHomᴰ {B} {Bᴰ} {n} {c} nᴰ cᴰ =
      loᴰ.introᴰ {Γ = B , n , c} {Γᴰ = Bᴰ , nᴰ , cᴰ} {p = tt} tt

  Lᴰ : Cᴰ.ob[ lo.L ]
  Lᴰ = loᴰ.vertexᴰ .fst

  nilᴰ : Mᴰ.Cᴰ [ lo.nil ][ Mᴰ.unitᴰ , Lᴰ ]
  nilᴰ = loᴰ.vertexᴰ .snd .fst

  consᴰ : ∀ x → Mᴰ.Cᴰ [ lo.cons x ][ Aᴰ x Mᴰ.⊗ᴰ Lᴰ , Lᴰ ]
  consᴰ = loᴰ.vertexᴰ .snd .snd

  foldᴰ : ∀ {B Bᴰ} {n : M.C [ M.unit , B ]}
    {c : ∀ x → M.C [ A x M.⊗ B , B ]}
    → Mᴰ.Cᴰ [ n ][ Mᴰ.unitᴰ , Bᴰ ]
    → (∀ x → Mᴰ.Cᴰ [ c x ][ Aᴰ x Mᴰ.⊗ᴰ Bᴰ , Bᴰ ])
    → Mᴰ.Cᴰ [ lo.fold n c ][ Lᴰ , Bᴰ ]
  foldᴰ nᴰ cᴰ = foldHomᴰ nᴰ cᴰ .fst

  fold-nilᴰ : ∀ {B Bᴰ} {n : M.C [ M.unit , B ]}
    {c : ∀ x → M.C [ A x M.⊗ B , B ]}
    (nᴰ : Mᴰ.Cᴰ [ n ][ Mᴰ.unitᴰ , Bᴰ ])
    (cᴰ : (∀ x → Mᴰ.Cᴰ [ c x ][ Aᴰ x Mᴰ.⊗ᴰ Bᴰ , Bᴰ ]))
    → (nilᴰ Cᴰ.⋆ᴰ foldᴰ nᴰ cᴰ) Cᴰ.∫≡ nᴰ
  fold-nilᴰ nᴰ cᴰ = foldHomᴰ nᴰ cᴰ .snd .fst

  fold-consᴰ : ∀ {B Bᴰ} {n : M.C [ M.unit , B ]}
    {c : ∀ x → M.C [ A x M.⊗ B , B ]}
    (nᴰ : Mᴰ.Cᴰ [ n ][ Mᴰ.unitᴰ , Bᴰ ])
    (cᴰ : (∀ x → Mᴰ.Cᴰ [ c x ][ Aᴰ x Mᴰ.⊗ᴰ Bᴰ , Bᴰ ]))
    → ∀ x → (consᴰ x Cᴰ.⋆ᴰ foldᴰ nᴰ cᴰ)
      Cᴰ.∫≡ ((Cᴰ.idᴰ Mᴰ.⊗ₕᴰ foldᴰ nᴰ cᴰ) Cᴰ.⋆ᴰ cᴰ x)
  fold-consᴰ nᴰ cᴰ = foldHomᴰ nᴰ cᴰ .snd .snd

  fold-ηᴰ : ∀ {B Bᴰ} {n : M.C [ M.unit , B ]}
    {c : ∀ x → M.C [ A x M.⊗ B , B ]} {h : M.C [ lo.L , B ]}
    (nᴰ : Mᴰ.Cᴰ [ n ][ Mᴰ.unitᴰ , Bᴰ ])
    (cᴰ : (∀ x → Mᴰ.Cᴰ [ c x ][ Aᴰ x Mᴰ.⊗ᴰ Bᴰ , Bᴰ ]))
    (hᴰ : Mᴰ.Cᴰ [ h ][ Lᴰ , Bᴰ ])
    → (nilᴰ Cᴰ.⋆ᴰ hᴰ) Cᴰ.∫≡ nᴰ
    → (∀ x → (consᴰ x Cᴰ.⋆ᴰ hᴰ) Cᴰ.∫≡ ((Cᴰ.idᴰ Mᴰ.⊗ₕᴰ hᴰ) Cᴰ.⋆ᴰ cᴰ x))
    → hᴰ Cᴰ.∫≡ foldᴰ nᴰ cᴰ
  fold-ηᴰ {B} {Bᴰ} {n} {c} {h} nᴰ cᴰ hᴰ p q =
    cong {B = λ _ → Σ (M.C [ lo.L , B ]) (λ e → Mᴰ.Cᴰ [ e ][ Lᴰ , Bᴰ ])}
      (λ k → k .fst .fst , k .snd .fst)
      (loᴰ.∫ηᴰ {Γ = B , n , c} {Γᴰ = Bᴰ , nᴰ , cᴰ}
        {f = h , cong fst p , λ x → cong fst (q x)} (hᴰ , p , q))
