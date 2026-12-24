using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex;

internal sealed class KhandhawitThresholdNonattainmentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At Khandhawit's analytic threshold, the second reduced angle pair cannot attain the hull area.",
        H("Nonattainment at Khandhawit's second threshold pair"),
        Blocks(Describe.Lean(
            DescribeId.Create("khandhawit-threshold-second-pair-nonattainment"),
            DeclarationHandle.Create("D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.result"),
            H("The second angular pair does not attain the threshold area"),
            StatementSource.FromAuthor(Disp(new Formula.Not(
                Seq(Operatorname, Grp(F.Id("secondPairAttainmentClaim")))))),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Theorem 2.7 of Khandhawit, arXiv:2612.00211v1, asks whether the second angular "
                    + "equality pair can attain the same hull area as the diagonal pair. The claim "
                    + "uses the balancing equation (37), the crossing of (41) and (42), and the "
                    + "independent threshold equation (44). The parameter lies strictly between 15/32 "
                    + "and 1/2, the balance angle between zero and pi/6, and the crossing angle "
                    + "between the balance angle and pi/6.")),
                Paragraph(Text(
                    "With the unit segment fixed, the hull contains a translated equilateral "
                    + "triangle of side 1/2 and a translated rectangle of sides a and (1−a)/2. "
                    + "Both translations range over the complex plane. The physical rectangle angle "
                    + "lies in [0, pi) and the triangle angle in [0, 2pi/3). The reduced class "
                    + "allows shifts by integer multiples of pi and pi/3, respectively, and "
                    + "simultaneous sign reversal. The claimed area is Lebesgue area exactly equal "
                    + "to one quarter of the cosine of pi/6 minus the balance angle.")),
                Paragraph(Text(
                    "Isometries reduce all four physical representatives to the same pair. In "
                    + "measure-preserving rectangle coordinates, equality in the height bound "
                    + "determines the hull from the segment endpoints and two triangle vertices. "
                    + "Equality in the weighted-width bound forces supporting contacts that this "
                    + "hull cannot supply. The refutation concerns the second pair at the threshold."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("khandhawit-threshold-second-pair-nonattainment"),
                ResolutionKind.Refuted)))));
}
