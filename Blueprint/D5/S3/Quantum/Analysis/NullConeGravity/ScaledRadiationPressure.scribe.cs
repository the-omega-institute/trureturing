using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class ScaledRadiationPressureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The radiation pressure at fixed squared slope has a uniform reciprocal-scale bound.",
        H("Radiation pressure variation at fixed slope"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("derivative-and-reciprocal-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/ScaledRadiationPressure.derivative_and_reciprocal_bound"),
                H("Exact scale derivative and uniform difference bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At a fixed nonnegative squared slope v, let the supplied rest variable lambda be at least one and satisfy lambda squared minus its reciprocal equal to X squared times v on positive scales X. The normalized pressure is the difference of twelve times lambda and three divided by lambda squared, all divided by X.")),
                    Paragraph(Text("The factored increment of the constitutive equation supplies continuity and the derivative of lambda. In the scale derivative of the pressure, the slope-dependent large terms cancel. The result is minus nine divided by X squared times lambda squared. After changing to the reciprocal scale, the absolute derivative is at most nine. The mean value theorem gives the corresponding difference bound for any two positive scales. The zero-slope branch attains this constant.")),
                    Paragraph(Text("The four-standing coherent crossing uses the bound to compare the pressure term over all squared slopes at a fixed spatial chart. The branch and the operator construction are supplied by the analytic argument. [Four-standing coherent crossing](https://github.com/the-omega-institute/trureturing-experiments/pull/2769)"))),
                DescribeRole.Theorem)
        ), []));
}
