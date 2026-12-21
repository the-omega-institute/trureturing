using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.SaganSundaramEL;

internal sealed class SaganDivisibleCutsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/sagansundaram2026orderedsetpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The block-size divisibility condition selects exactly the divisible proper prefix cuts.",
        H("Divisible ordered partitions and proper cuts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("divisible-block-sizes-and-cut-ranks"),
                DeclarationHandle.Create(Module + ".blockDivisible_iff_cutDivisible"),
                H("Exact restriction by block sizes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For an ordered partition of Fin n, every block has size divisible by d exactly when d divides n and every proper cumulative cut has size divisible by d. Prefix sizes are successive sums of block sizes, and each block size is the difference of successive prefix sizes, including the final prefix of size n.")),
                    Paragraph(Text("Above the adjoined bottom, the order is adjacent coarsening and every cover is deletion of one proper cut. The forgetful map reflects order, and no native face above a retained nonbottom face can acquire a missing cut."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("divisible-cut-order-iso"),
                DeclarationHandle.Create(Module + ".mobiusOrderIso"),
                H("Comparison with the existing Möbius order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For positive n with d dividing n, the divisible face poset is order-isomorphic to the existing divisible cut order on the full ground set with a fresh bottom. The isomorphism preserves the actual finite family of proper prefix sets. Both orders are reverse inclusion on those families.")),
                    Paragraph(Text("When n = 0, the labeling model has just its bottom element, in agreement with the singleton ordered-partition convention."))),
                DescribeRole.Definition))));
}
