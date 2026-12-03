using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GeneralizedCayley;

internal sealed class RegularityReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/khaefiseiedali2026generalizedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Internal and exterior selections characterize subgroup regularity.",
        H("Regularity Reduction"),
        Blocks(
            Paragraph(Text("Split the connection set into its part in H and its exterior part. The perfect-code condition is exactly the existence of a uniform exterior selection of size one in each right coset.")),
            Describe.Lean(
                DescribeId.Create("externalselection"),
                DeclarationHandle.Create(Prefix + "ExternalSelection"),
                H("ExternalSelection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose an invariant set outside H and W with exactly b entries in each exterior right coset."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("regular-split"),
                DeclarationHandle.Create(Prefix + "regular_split"),
                H("regular_split"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (a b : ℕ), SubgroupRegularSet α H a b ↔ (∃ S ⊆ ↑H \\ omega α, Stable (iota α) S ∧ S.ncard = a) ∧ ExternalSelection α H b"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("perfect-iff-external"),
                DeclarationHandle.Create(Prefix + "perfect_iff_external"),
                H("perfect_iff_external"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → (SubgroupPerfectCode α H ↔ ExternalSelection α H 1)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("externalclassification"),
                DeclarationHandle.Create(Prefix + "ExternalClassification"),
                H("ExternalClassification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every b, an exterior selection exists precisely when every exterior coset has capacity at least b and b is even or an exterior selection of size one exists."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("classification-of-external"),
                DeclarationHandle.Create(Prefix + "classification_of_external"),
                H("classification_of_external"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Fintype G] [inst_1 : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ↑H ≠ Set.univ → ExternalClassification α H → ∀ (a b : ℕ), SubgroupRegularSet α H a b ↔ a ≤ (↑H \\ omega α).ncard ∧ b ≤ Lmin α H ∧ (a % 2 = 0 ∨ Nonempty ↑((↑H).inter (Omega α))) ∧ (b % 2 = 0 ∨ SubgroupPerfectCode α H)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cardset"),
                DeclarationHandle.Create(Prefix + "cardSet"),
                H("cardSet"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Natural cardinality of a set in the finite group."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("claim"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let G be a finite group, α an involutory automorphism, and H a proper α-invariant subgroup. Assume W is a subgroup. For every pair of natural numbers a and b, H is a regular set of valencies a and b exactly when a is at most the size of H outside W, b is at most the exterior capacity, a is even or H contains a point of Omega, and b is even or H is a subgroup perfect code. The exterior capacity is the minimum of the sizes of Hx outside W over x outside H."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("claim-of-external"),
                DeclarationHandle.Create(Prefix + "claim_of_external"),
                H("claim_of_external"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("(∀ (G : Type) [Fintype G] [inst : Group G] (α : G ≃* G), Function.Involutive ⇑α → ∀ (H : Subgroup G), ↑H ≠ Set.univ → AlphaInvariant α H → OmegaIsSubgroup α → ExternalClassification α H) → claim"))),
                DescribeRole.Theorem))));
}
