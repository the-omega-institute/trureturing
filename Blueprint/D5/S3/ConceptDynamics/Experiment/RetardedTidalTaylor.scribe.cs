using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Experiment;

internal sealed class RetardedTidalTaylorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A signed linear timing response and a quadratic remainder for a filtered tide.",
        H("Common timing shift of a filtered retarded tide"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("retarded-tidal-common-shift-remainder"),
                DeclarationHandle.Create("D5/S3/ConceptDynamics/Experiment/RetardedTidalTaylor.common_shift_remainder"),
                H("Signed first-order retarded readout under a common timing shift"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The linear approximation multiplies the common phase shift by the filtered readout of the time derivative at the nominal retarded times. Both the spatial integrals and the finite filter sum keep their signs.")),
                    Paragraph(Text("For each tap and source point, Taylor's theorem bounds the residual by half the squared shift times a second-derivative envelope on the traversed interval. After spatial integration and summation, the remainder bound is multiplied by the absolute gain and the sum of absolute tap weights.")),
                    Paragraph(Text("The compact-source replay encloses the full signed phase slope by exact rational estimates at finite detector distance. A positive time delay corresponds to a negative phase shift and lowers the score in the certified interval.")),
                    Paragraph(Text("Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1767"))),
                DescribeRole.Theorem)), []));
}
