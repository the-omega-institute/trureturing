using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.FiniteCausalPortGraph;

internal sealed class MatchedFiniteInstrumentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create()
    {
        var theoremId = DescribeId.Create("common-normalized-compression-iff");
        return DocumentDefinition.Create(ScribeNode.Create(
            "A Choi and trace criterion for a common normalized logical instrument.",
            H("Matched finite instruments"),
            Blocks(Describe.Lean(
                theoremId,
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedFiniteInstrument.common_normalized_compression_iff"),
                H("Common normalized compression"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Quantum/watrous2018theory")),
                Blocks(
                    Paragraph(Text(
                        "At a fixed history take two finite complex Kraus instruments J and J′, each normalized " +
                        "over all visible records and hidden labels. Fix a bijection e of their complete visible " +
                        "record sets. Use common finite logical input and output types A and B, prescribed input " +
                        "isometries U and U′, and prescribed output isometries V(a) and V′(b) at every record. " +
                        "The ambient dimensions and hidden label counts may differ between the two charts.")),
                    Paragraph(Text(
                        "Compress each Kraus operator to V(a)† K(a,m) U on the left and its primed counterpart " +
                        "on the right. Take the canonical unnormalized, output-first Choi matrix of each " +
                        "compressed branch map. The two tests are equality of these matrices at a and e(a) " +
                        "for every left record a, and equality of the total left Choi trace to the cardinality of A.")),
                    Paragraph(Text(
                        "The tests hold exactly when there is a normalized logical instrument L from A to B " +
                        "and a bijection f from the left records to its records with the following property. " +
                        "For every left record a and every complex matrix X on A, the left ambient branch at a " +
                        "applied to U X U† equals the logical branch at f(a) on X embedded by V(a). On the " +
                        "right the actual branch at e(a) applied to U′ X U′† equals the same logical output " +
                        "embedded by V′(e(a)). Every alternative normalized witness satisfying the left " +
                        "equations alone has the same aligned complex-linear completely positive branch maps.")),
                    Paragraph(Text(
                        "The record bijection transfers the trace equality to the right. On each chart the " +
                        "orthogonal Gram split gives a sum of nonnegative residual traces equal to zero. " +
                        "Each residual vanishes, so the left compressed Kraus family gives a normalized " +
                        "witness with the identity record alignment. Compressing the actual branch equations " +
                        "identifies both compressed maps with the witness branch. Its normalization gives " +
                        "the trace equality, and the left compression alone gives uniqueness.")),
                    Paragraph(Text(
                        "A folded-cut application requires its realized instruments, full record alignment, " +
                        "and specified frames at the chosen history. Normalization before conditioning " +
                        "includes any actual failure records."))),
                DescribeRole.Theorem)),
            [DocumentEdge.NarrativeReference.ToDescribe(
                GidRef.Create("D5/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedFiniteInstrument"), theoremId)]));
    }
}
