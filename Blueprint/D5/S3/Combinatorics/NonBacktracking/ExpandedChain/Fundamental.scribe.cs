using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class FundamentalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Fundamental.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite nonempty doubly stochastic chain with positive-transition reachability has the fundamental inverse (I − Q + J)⁻¹, where J has uniform entries.",
        H("Fundamental matrix of a finite chain"),
        Blocks(
            Describe.Lean(DescribeId.Create("eq-of-positive-of-maximum"),
                DeclarationHandle.Create(Prefix + "eq_of_positive_of_maximum"), H("Propagation of a maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If a function is maximal at a state and its stochastic average equals that maximum, every positive-weight successor has the same value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fundamental-spec"),
                DeclarationHandle.Create(Prefix + "fundamental_spec"), H("Fundamental inverse identities"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The positive-transition maximum principle proves invertibility, and the uniform row and column sums give the normalization identities of the inverse."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-potential-spec"),
                DeclarationHandle.Create(Prefix + "core_potential_spec"), H("Poisson potential for a target strand"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The inverse applied to the length forcing term gives the core potential with the required Poisson difference."))), DescribeRole.Theorem))));
}
