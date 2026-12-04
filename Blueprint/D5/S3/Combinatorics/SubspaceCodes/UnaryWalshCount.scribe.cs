using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;
internal sealed class UnaryWalshCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unary-weight signed readout decodes a level count, and the marked bipartite shell detects perfect matchings.",
        H("Unary-weight Walsh count readout"),
        Blocks(
            Describe.Lean(DescribeId.Create("unary-single-readout-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unarySingleReadout_count"),
                H("Decode a target multiplicity from one weighted sign readout"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An independent target selector folds by sign reversal. Among the shifted unit-sign tail assignments, only the all-minus assignment contributes the residual carry, and sufficiently spaced nonzero integer shells remain linear. Dividing the aggregate by eight leaves a residue exactly equal to the prescribed level multiplicity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-edge-shell-perfect-matching"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.oddEdgeShell_perfectMatching"),
                H("Identify the odd-degree edge shell of a bipartite matching"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a square bipartite graph a subset with one edge per left vertex on average and positive odd degrees has exactly one edge at every vertex, by counting incidences on both sides. The selector-weight lemma isolates the required shell from the even sector and its complement."))),
                DescribeRole.Theorem))));
}
