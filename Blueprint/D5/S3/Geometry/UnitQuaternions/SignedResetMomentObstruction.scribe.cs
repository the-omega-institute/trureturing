using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class SignedResetMomentObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/SignedResetMomentObstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two signed reset controls can cancel the lower moments of an equal-short clock split.",
        H("Exact sixth-moment separation of signed reset clocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("lower-moment-controls"),
                DeclarationHandle.Create(Module + ".lower_moments_iff_unique_controls"),
                H("Unique simultaneous matching of the second and fourth moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The pair durations are a and b+d and the triple durations are a, b and d. "
                        + "The second marginal mismatch rate is fixed. The difference of the first marginal and pair rates, "
                        + "together with the excess interior mass of the triple, gives two independent real controls. "
                        + "Expanding the signed radial moments at the four radii and eliminating the second moment "
                        + "determines both controls exactly when 0 < b < a < d."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sixth-moment-gap"),
                DeclarationHandle.Create(Module + ".sixth_gap_of_equal_lower_moments"),
                H("The sixth moment separates all lower-moment matches"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Substituting the two denominator-cleared lower-moment equations into the sixth moment "
                        + "leaves the product 32 times the second mismatch rate, b, d, a²−b² and d²−a². "
                        + "Every factor is strictly positive under the stated hypotheses, so the first two even moments "
                        + "cannot determine equality of the full signed reset laws."))),
                DescribeRole.Theorem))));
}
