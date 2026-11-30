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
                        + "every 0<t<ε. Then the measures are equal. The finite geometric remainder and dominated convergence recover "
                        + "all monomial moments at t=0. Polynomial density and uniqueness of the representing measure then give "
                        + "equality."))),
                DescribeRole.Theorem))));
}
