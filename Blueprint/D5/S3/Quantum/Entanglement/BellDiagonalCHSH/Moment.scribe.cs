using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class MomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conditional Bell-diagonal CHSH second moment.",
        H("The second moment at fixed Bell concurrence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("score-second-moment"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Moment.score_second_moment"),
                H("Mean squared optimized spin CHSH score"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.D(0), F.Lt, F.Id("c"), F.Lt, F.D(1), F.Implies, F.Sp,
                    F.Frac,
                    F.Grp(F.Int, F.Underscore, F.Grp(F.Id("S"), F.Open, F.Id("c"), F.Close),
                        F.Id("X"), F.Open, F.Id("c"), F.Comma, F.Id("p"), F.Close,
                        F.Caret, F.D(2), F.Thin, F.Id("dp")),
                    F.Grp(F.Id("V"), F.Open, F.Id("S"), F.Open, F.Id("c"), F.Close, F.Close),
                    F.Eq, F.Frac,
                    F.Grp(F.D(1, 9), F.Id("c"), F.Caret, F.D(2), F.Plus, F.D(2, 2), F.Id("c"),
                        F.Plus, F.D(1, 3)),
                    F.Grp(F.D(2, 7))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ProcessReconstruction/horodecki1995violating")),
                Blocks(
                    Paragraph(Text("For real concurrence c with 0 < c < 1, S(c) is the chart of one Bell corner " +
                        "and V is projected Lebesgue area. The Horodecki criterion identifies the spectral score " +
                        "X(c,p) with S_max/2, where S_max is optimized over unit Pauli spin settings. " +
                        "The orthonormal coordinates of CornerTransport.volume_intrinsic multiply area by √3. " +
                        "That factor multiplies the integral and its positive normalizing area, so it cancels. " +
                        "The four corners have identical squared-score laws under the sign changes, so their " +
                        "union has the same normalized mean.")),
                    Paragraph(Text("The six ordered sectors give identical integrals because the squared score is " +
                        "permutation invariant. In the sector with x ≥ y ≥ z, the score squared is x²+y². " +
                        "The area-preserving rotation takes this sector to a triangle with a ≤ u ≤ b and " +
                        "0 ≤ v ≤ 3(u−a), where a = √2(1+2c)/3 and b = (1+c)/√2. The integrand becomes u²+v². " +
                        "Integrating first in v gives 3u²(u−a)+9(u−a)³. With d = b−a, the remaining integral " +
                        "is 3a²d²/2+2ad³+3d⁴. Multiply by six and divide by V(S(c)) = (1−c)²/2. " +
                        "Substituting d = (1−c)/(3√2) gives the displayed polynomial.")),
                    Paragraph(Text("As c tends to zero through positive values, the mean tends to 13/27, the " +
                        "boundary-face mean. Ambient volume conditioned on C = 0 instead uses the full " +
                        "three-dimensional separable octahedron. As c tends to one from below, the mean tends " +
                        "to 2. At c = 1 the four Bell points each have score squared 2 and the intrinsic " +
                        "two-dimensional area vanishes."))),
                DescribeRole.Theorem))));
}
