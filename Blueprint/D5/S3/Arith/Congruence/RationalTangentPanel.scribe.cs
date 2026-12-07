using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Congruence;

internal sealed class RationalTangentPanelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a rational direction panel with vanishing fourth harmonic, the total multiplicity is divisible by 2304, and 2304 is the least positive total.",
        H("Fourth-harmonic cancellation on a rational circle"),
        Blocks(Describe.Lean(
            DescribeId.Create("sharp-panel-size"),
            DeclarationHandle.Create("D5/S3/Arith/Congruence/RationalTangentPanel.sharp_panel_size"),
            H("Sharp divisibility of the total multiplicity"),
            StatementSource.FromAuthor(SharpDivisibility()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Fix any positive integral radius r. For each of finitely many indices choose "
                    + "integer coordinates (a,b) satisfying a²+b²=r² and a natural multiplicity w. "
                    + "Its rational unit direction is (a/r,b/r). The frequency-four harmonic has integral "
                    + "numerator H+iK=(a+ib)⁴. Write H_w and K_w for the weighted sums of H and K. If both vanish, the total "
                    + "multiplicity N is divisible by 2304. Zero weights, repeated coordinates and N=0 "
                    + "are allowed. Clearing the finitely many rational denominators gives one common radius.")),
                Paragraph(Text("At radius 5 take (5,0), (3,4) and (3,−4) with multiplicities 1054, 625 "
                    + "and 625. Their fourth powers have real parts 625, −527 and −527 and imaginary "
                    + "parts 0, −336 and 336, respectively. Both weighted sums are zero and the counts "
                    + "add to 2304. Thus 2304 is the smallest positive total.")),
                Paragraph(Text("When r is coprime to 6, the Pythagorean identity gives 12 dividing ab "
                    + "and a²−b² odd. Put u=ab/12. Since u(u−1) is even, the identities "
                    + "r⁴−H=8(ab)² and K=4ab(a²−b²) imply r⁴−H−24K is a multiple of 2304. "
                    + "Summing with the multiplicities and cancelling r⁴ gives the divisibility of N. "
                    + "If 2 or 3 divides r, the circle equation forces the same prime to divide both "
                    + "coordinates at every site. Dividing the coordinates and radius by this prime "
                    + "scales each fourth power by its inverse fourth power and preserves the vanishing "
                    + "sums. Descent on the positive radius reaches the coprime case."))),
            DescribeRole.Theorem))));

    private static Formula SharpDivisibility()
    {
        var total = F.Id("N");
        return Disp(Seq(F.Id("H"), Underscore, Grp(F.Id("w")), Eq, D(0), Comma, Sp,
            F.Id("K"), Underscore, Grp(F.Id("w")), Eq, D(0), Rightarrow, Sp,
            D(2, 3, 0, 4), Mid, Sp, total, Comma, Quad, Sp, D(1, 0, 5, 4), Plus, D(6, 2, 5), Plus, D(6, 2, 5), Eq, D(2, 3, 0, 4)));
    }
}
