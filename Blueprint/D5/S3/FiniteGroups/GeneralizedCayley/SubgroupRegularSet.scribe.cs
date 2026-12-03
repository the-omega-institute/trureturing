using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GeneralizedCayley;

internal sealed class SubgroupRegularSetDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/khaefiseiedali2026generalizedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact classification of regular subgroups in generalized Cayley graphs.",
        H("Subgroup Regular Set"),
        Blocks(
            Paragraph(Text("The minimum admissible size of an exterior right coset is the exact exterior bound. For a proper subgroup H of a finite group, when W is a subgroup, this minimum equals the piecewise capacity in Lemma 4.1 and Definition 4.4 of Khaefi–Seiedali. If W is contained in H, every exterior right coset avoids W and has size |H|. Otherwise, for any right coset that meets W, right multiplication by an element of its intersection with W identifies H outside W with the admissible part of that coset. Disjoint cosets have size |H|, and an element of W outside H supplies an exterior coset that attains the smaller bound. Substituting the paper’s capacity identity into the theorem gives the same existence criterion in the notation of Theorem 4.7 for every subgroup W of the indicated form.")),
            Describe.Lean(
                DescribeId.Create("classification-lmin"),
                DeclarationHandle.Create(Prefix + "classification_lmin"),
                H("classification_lmin"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let G be a finite group, α an involutory automorphism, and H a proper α-invariant subgroup. For every pair of natural numbers a and b, H is an (a,b)-regular set in some admissible generalized Cayley graph exactly when a is at most the size of H outside W, b is at most the exterior capacity, a is even or H contains a point of Omega, and b is even or H is a subgroup perfect code. The exterior capacity is the minimum of the sizes of Hx outside W over x outside H."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("result"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let G be a finite group, α an involutory automorphism, and H a proper α-invariant subgroup. Assume W is a subgroup. For every pair of natural numbers a and b, H is an (a,b)-regular set in some admissible generalized Cayley graph exactly when a is at most the size of H outside W, b is at most the exterior capacity, a is even or H contains a point of Omega, and b is even or H is a subgroup perfect code. The exterior capacity is the minimum of the sizes of Hx outside W over x outside H."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khaefi-seiedali-generalized-cayley-regular-subgroups"),
                    ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("block"),
                DeclarationHandle.Create(Prefix + "block"),
                H("block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The union of the double cosets of x and of its image under iota."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("block-eq-of-mem"),
                DeclarationHandle.Create(Prefix + "block_eq_of_mem"),
                H("block_eq_of_mem"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x y : G}, y ∈ block α H x → block α H y = block α H x"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-stable"),
                DeclarationHandle.Create(Prefix + "block_stable"),
                H("block_stable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (x : G), Stable (iota α) (block α H x)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("block-outside"),
                DeclarationHandle.Create(Prefix + "block_outside"),
                H("block_outside"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, x ∉ H → block α H x ⊆ (↑H)ᶜ"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("coset-in-block"),
                DeclarationHandle.Create(Prefix + "coset_in_block"),
                H("coset_in_block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} {H : Subgroup G} {x y : G}, y ∈ block α H x → rightCoset H y ⊆ block α H x"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("paired-block-selection"),
                DeclarationHandle.Create(Prefix + "paired_block_selection"),
                H("paired_block_selection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) ≠ D H x → ∀ b ≤ (rightCoset H x \\ omega α).ncard, RowSelection H (iota α) (block α H x) (block α H x \\ omega α) b"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stable-block-selection"),
                DeclarationHandle.Create(Prefix + "stable_block_selection"),
                H("stable_block_selection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) = D H x → ∀ (b : ℕ), b ≤ (rightCoset H x \\ omega α).ncard → (b % 2 = 0 ∨ Nat.card ↑(Rows H (D H x)) % 2 = 0 ∨ ∃ y ∈ D H x, y ∈ Omega α) → RowSelection H (iota α) (block α H x) (block α H x \\ omega α) b"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("selection-card"),
                DeclarationHandle.Create(Prefix + "selection_card"),
                H("selection_card"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [Fintype G] [inst : Group G] {H : Subgroup G} {x : G} {S : Set G}, S ⊆ D H x → ∀ (b : ℕ), (∀ y ∈ D H x, (S ∩ rightCoset H y).ncard = b) → S.ncard = Nat.card ↑(Rows H (D H x)) * b"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("odd-selection-block-condition"),
                DeclarationHandle.Create(Prefix + "odd_selection_block_condition"),
                H("odd_selection_block_condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For b = 1 this gives the stable-block necessity direction of Lemma 2.2 of Khaefi–Seiedali. ∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, x ∉ H → D H (iota α x) = D H x → ∀ {b : ℕ}, b % 2 ≠ 0 → ExternalSelection α H b → Nat.card ↑(Rows H (D H x)) % 2 = 0 ∨ ∃ y ∈ D H x, y ∈ Omega α"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("external-of-blocks"),
                DeclarationHandle.Create(Prefix + "external_of_blocks"),
                H("external_of_blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (b : ℕ), (∀ x ∉ H, RowSelection H (iota α) (block α H x) (block α H x \\ omega α) b) → ExternalSelection α H b"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("external-classification"),
                DeclarationHandle.Create(Prefix + "external_classification"),
                H("external_classification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ExternalClassification α H"))),
                DescribeRole.Theorem))));
}
