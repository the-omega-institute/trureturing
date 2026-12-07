using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class BeatonCameronUpperDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On every nonempty finite carrier, the balanced complete bipartite graph has a greatest real independence root in [−1, 0). Its evaluation is at most that of every triangle-free graph on that carrier throughout the interval from that root to zero.",
        H("The balanced bipartite bound on its full root interval"),
        Blocks(Describe.Lean(
            DescribeId.Create("beaton-cameron-upper-comparison"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Polynomials/BeatonCameronUpper.beaton55_upper"),
            H("The balanced bipartite bound on its full root interval"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("On every nonempty finite carrier, the balanced complete bipartite graph has a greatest real independence root in [−1, 0). Its evaluation is at most that of every triangle-free graph on that carrier throughout the interval from that root to zero.")),
                Paragraph(Text("Twin-class copying weakly lowers the evaluation and decreases the number of neighborhood classes. The terminal multipartite graph has at most two parts, and balancing those parts lowers the evaluation further. A maximizing root witness identifies the interval endpoint. The resulting comparison supplies the upper branch of beaton_cameron."))),
            DescribeRole.Theorem)),
        []));
}
