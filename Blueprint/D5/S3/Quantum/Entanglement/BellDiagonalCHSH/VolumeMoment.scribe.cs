using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class VolumeMomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The mean squared optimized CHSH half-score under uniform Bell-diagonal volume.",
        H("Volume means of the squared CHSH half-score"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("octahedron-score-second-moment"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/VolumeMoment.octahedron_score_second_moment"),
                H("Mean in the separable octahedron"),
                MeanStatement("O", F.D(1, 3), F.D(4, 5)),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ProcessReconstruction/horodecki1995violating")),
                Blocks(
                    Paragraph(Text("Let O be the separable octahedron and Q the maximum of the three pair sums " +
                        "of squared correlation coordinates. The Horodecki criterion gives Q as the square of " +
                        "the optimized spin CHSH half-score. Use ordinary three-dimensional Lebesgue " +
                        "measure, divided by the volume of O.")),
                    Paragraph(Text("Reflections preserve Q and identify the eight octants up to their null " +
                        "coordinate-plane boundaries. In a nonnegative octant, the sum s of the coordinates " +
                        "ranges from zero to one. The coordinates (s,x,y) map to (x,y,s−x−y) with determinant " +
                        "one. The projected section is the unit triangle dilated by s. Its area scales by s² " +
                        "and Q scales by s². The zero chart has area 1/2 and mean 13/27, so the section integral " +
                        "is (13/54)s⁴. Its integral in s is 13/270. Eight copies give 52/135. Dividing by the " +
                        "octahedron volume 4/3 yields 13/45."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tetrahedron-score-second-moment"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/VolumeMoment.tetrahedron_score_second_moment"),
                H("Mean in the Bell tetrahedron"),
                MeanStatement("T", F.D(4, 7), F.D(9, 0)),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ProcessReconstruction/horodecki1995violating")),
                Blocks(
                    Paragraph(Text("Use normalized three-dimensional Lebesgue volume on the entire physical " +
                        "Bell tetrahedron T. It is the union of the separable octahedron and four disjoint " +
                        "positive-concurrence corners. In each corner the winning Bell weight exceeds one half.")),
                    Paragraph(Text("The sum chart in signed coordinates has s=1+2c for concurrence c. The " +
                        "projected area is (1−c)²/2, the projected mean is (19c²+22c+13)/27, and ds=2 dc. " +
                        "The endpoints have zero three-dimensional volume. Integrating the resulting polynomial " +
                        "gives 34/135 in each corner. Adding the octahedron integral gives 188/135, and dividing " +
                        "by the tetrahedron volume 8/3 yields 47/90."))),
                DescribeRole.Theorem))));

    private static StatementSource MeanStatement(string domain, Formula numerator, Formula denominator) =>
        StatementSource.FromAuthor(F.Disp(F.Seq(
            F.Frac,
            F.Grp(F.Int, F.Underscore, F.Grp(F.Id(domain)),
                F.Id("Q"), F.Open, F.Id("p"), F.Close, F.Thin, F.Id("dp")),
            F.Grp(F.Id("V"), F.Open, F.Id(domain), F.Close),
            F.Eq, F.Frac, F.Grp(numerator), F.Grp(denominator))));
}
