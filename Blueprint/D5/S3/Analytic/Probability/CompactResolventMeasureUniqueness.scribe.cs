using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability;

internal sealed class CompactResolventMeasureUniquenessDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Probability/CompactResolventMeasureUniqueness";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local resolvent integrals determine finite measures.",
        H("Local resolvent integrals determine finite measures"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("eq-of-unitinterval-resolvent-integrals"),
                DeclarationHandle.Create(Module + ".eq_of_unitInterval_resolvent_integrals"),
                H("Uniqueness from local resolvent tests"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "For any two finite Borel measures on [0,1] and any ε>0, suppose their integrals of x↦(1+t x)⁻¹ agree for "
                        + "every 0<t<ε. Then the measures are equal. The finite geometric remainder bounds each error by t times the measure mass. "
                        + "Squeezing at t=0 recovers all monomial moments. Polynomial density and uniqueness then give "
                        + "equality."))),
                DescribeRole.Theorem))));
}
