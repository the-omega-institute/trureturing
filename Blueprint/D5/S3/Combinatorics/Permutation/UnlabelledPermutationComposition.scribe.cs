using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class UnlabelledPermutationCompositionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition.";
    private static readonly LibraryNoteRef Switches =
        LibraryNoteRef.Create("D5/L/GraphMatchings/elmaalouly2025perfectmatchings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact recovery of a pair of permutations or their composite from one multiset of encoded entries.",
        H("Recovery from two unlabelled permutation graphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("unlabelled-permutation-observation"),
                DeclarationHandle.Create(Owner + "observe"), H("Encoded multiset observation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For two permutations A and B of the same finite carrier, the observation adds the multisets of pairs (a(i), c(A(i))) and (b(j), d(B(j))). The four codes are fixed, and each observed pair retains its multiplicity."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("unlabelled-permutation-composite"),
                DeclarationHandle.Create(Owner + "composite_recovery_iff"), H("Recovering the composite"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Switches),
                Blocks(
                    Paragraph(Text("A single decoder returns B after A for every pair exactly when all four codes are injective and one of the following holds. The set U of second input labels whose b-code occurs among the a-codes has at most one element. The set W of first output labels whose c-code occurs among the d-codes has at most one element. Or U and W coincide as a two-element subset of the shared carrier.")),
                    Paragraph(Text("For an identical observation, a moved first-factor value must have its code among the second-factor output codes. A moved second-factor input must have its code among the first-factor input codes. When both overlap sets are the same pair, a change in either factor forces a change in both and the two intermediate transpositions cancel.")),
                    Paragraph(Text("A repeated code permits a transposition in one factor while keeping the other factor fixed, which changes the composite. For injective codes, choose any pair from each overlap. Finite extension realizes crossed assignments whose two switched rows give the same multiset. Distinct intermediate pairs yield distinct composites. The two-edge switch is part of the classical alternating-cycle construction for perfect matchings."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unlabelled-permutation-factors"),
                DeclarationHandle.Create(Owner + "factor_recovery_iff"), H("Recovering both factors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A single decoder returns every ordered permutation pair from its observation exactly when all four codes are injective and U or W has at most one element. A permutation fixed off a set of size at most one is the identity. Fixing one factor determines the other by multiset cancellation and injectivity of its codes.")),
                    Paragraph(Text("When both overlaps contain a pair, the crossed assignments give different factors even in the common two-element case. The empty or singleton carrier meets the small-overlap conditions and has a unique ordered pair of permutations."))),
                DescribeRole.Theorem)),
        []));
}
