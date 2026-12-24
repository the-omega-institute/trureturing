using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class PowerCutoffHolderPrimitiveRateDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/PowerCutoffHolderPrimitiveRate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Power primitive estimates determine the leading density and the curvature of a quadratic cutoff.",
        H("Power primitive remainders and ordinary cutoff curvature"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("density-rate-of-holder-power-primitive"),
                DeclarationHandle.Create(Gid + ".density_rate_of_holder_power_primitive"),
                H("Recovering the density at a general power"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "On (0,δ), where δ>0, suppose P has derivative g and g satisfies a uniform "
                        + "pairwise α-Hölder bound. Take α>0, p≥1+α and c real. If "
                        + "P(t)−ct^p=o(t^q) as t tends to zero from above, with "
                        + "q=(p−1)+(p−1)/α, then g(t)/t^(p−1) tends to pc.")),
                    Paragraph(Text(
                        "Use the mean value theorem on the remainder over a forward interval of "
                        + "length η·t^((p−1)/α). The normalized error from the modulus is at "
                        + "most a constant times η^α. For fixed η the normalized remainder "
                        + "difference tends to zero. The ratio of the intermediate point to t "
                        + "lies between 1 and 1+η. Continuity of the power at 1 controls the "
                        + "contribution from ct^p as η tends to zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quadratic-cutoff-power-curvature-of-holder-primitive-remainders"),
                DeclarationHandle.Create(Gid + ".quadratic_cutoff_power_curvature_of_holder_primitive_remainders"),
                H("Unequal powers at matched cutoffs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the positive part of a real profile f be continuous on [−1,1], "
                        + "and give the cap C that density there. Fix −1<r<1, budget "
                        + "B=C((r,1]), anchor b=1−r, and the fixed-budget envelope H of −x². "
                        + "The incoming profiles f(−1+t) and f(r+t) have uniform pairwise "
                        + "Hölder bounds with positive exponents αL and αR respectively on "
                        + "[0,min(δ,1−r)] for some δ>0. On each side take pi≥1+αi and ci>0, "
                        + "and assume its primitive differs from ci·t^pi by "
                        + "o(t^((pi−1)+(pi−1)/αi)) at zero from above.")),
                    Paragraph(Text(
                        "The signed incoming profiles have positive normalized limits, so "
                        + "taking the positive part leaves each profile unchanged near its "
                        + "incoming endpoint. H is C² at b and H″(b)=B/2. Both H and H′ are "
                        + "differentiable at b−s for all sufficiently small s>0. Write p=max(pL,pR) "
                        + "and let σ be the sum of ci^(−1/pi) over the sides with pi=p. "
                        + "Then (H″(b−s)−B/2)/s^(p−1) tends to (r+1)·p·σ^(−p) "
                        + "as s tends to zero from above."))),
                DescribeRole.Theorem))));
}
