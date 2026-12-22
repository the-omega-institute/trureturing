using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class DyadicHolderCurvaturePulseProfileDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/DyadicHolderCurvaturePulseProfile";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dyadic pulses realize curvature cluster intervals with a uniform pairwise Hölder bound.",
        H("Hölder incoming profiles with a prescribed cluster interval"),
        Blocks(Describe.Lean(
            DescribeId.Create("dyadic-holder-curvature-pulse-profile"),
            DeclarationHandle.Create(Gid + ".dyadic_holder_curvature_pulse_profile"),
            H("A positive Hölder profile with a controlled primitive"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix 0<α<1 and 0≤l≤1/4≤u, and set γ=1/α−1. There are real profiles g and k "
                    + "with g continuous, g(0)=0, and g(t)>0 for t>0. For all real t, g(t)=4t k(t), "
                    + "and k(t) lies in [l,u]. Its right-hand cluster set at zero is [l,u].")),
                Paragraph(Text(
                    "For t>0 the absolute difference between the primitive of g from zero to t "
                    + "and t²/2 is at most (2u)(4/3)(8/7)^(2+γ)t^(1+1/α). On [0,1] any two inputs "
                    + "satisfy the Hölder bound with constant 1+32u·8^α and exponent α.")),
                Paragraph(Text(
                    "The centers are a_n=2^(−n−3) with half-widths a_n^(1/α)/8. The tent at an even "
                    + "center reaches u, and the tent at an odd center reaches l+(1/4−l)/(n+2). "
                    + "Between tents the readout is 1/4. At most two weighted tents contribute to "
                    + "a difference between two points. Their amplitudes and slopes give a uniform "
                    + "Hölder estimate, including across gaps and at zero. The integral estimates "
                    + "sum a geometric tail over the tents meeting [0,t]."))),
            DescribeRole.Theorem))));
}
