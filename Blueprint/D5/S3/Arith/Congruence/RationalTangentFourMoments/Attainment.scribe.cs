using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Congruence.RationalTangentFourMoments;

internal sealed class RationalTangentFourMomentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every positive multiple of 2304 is attained by a conjugation-symmetric rational circle panel with four vanishing complex moments.",
        H("Four harmonics on a radius-five circle"),
        Blocks(Describe.Lean(
            DescribeId.Create("four-harmonics-attained"),
            DeclarationHandle.Create("D5/S3/Arith/Congruence/RationalTangentFourMoments/Attainment.four_harmonics_attained"),
            H("Simultaneous attainment by a conjugation-symmetric table"),
            StatementSource.FromAuthor(Disp(Seq(F.Id("N"), Eq, D(2, 3, 0, 4), F.Id("m"), Comma, Quad, Sp,
                Sum, Underscore, Grp(F.Id("j")), F.Id("w"), Underscore, Grp(F.Id("j")),
                F.Id("z"), Underscore, Grp(F.Id("j")), Caret, Grp(F.Id("k")), Eq, D(0),
                Quad, Sp, D(1), Leq, Sp, F.Id("k"), Leq, D(4)))),
            AssessedProvenance.FromLiterature(
                LibraryNoteRef.Create("D5/L/Fourier/omegaunification2026uniformfourth")),
            Blocks(
                Paragraph(Text("For each positive integer m, take ten integer pairs on the positive radius-five circle. "
                    + "Dividing both coordinates by five gives rational unit phases. The multiplicities are all positive and sum to 2304m. "
                    + "An involution of the ten index positions preserves the real coordinate and multiplicity and negates the imaginary coordinate.")),
                Paragraph(Text("The points (5,0) and (−5,0) carry 358m and 288m entries. Each member of "
                    + "(0,±5), (3,±4), (−3,±4) and (−4,±3) carries 204m, 300m, 225m and 100m entries respectively. "
                    + "An address is sampled uniformly from all entries, including repetitions.")),
                Paragraph(Text("For an integer pair (x,y), multiplying (u,v) by this pair gives (xu−yv,yu+xv). "
                    + "Starting at (1,0), the first four steps compute the real and imaginary power numerators. "
                    + "The weighted sums of both coordinates vanish at each of those orders for the displayed table with m equal to one. "
                    + "Multiplication of each weight by m multiplies each sum by m. The kth moment of the uniform address law is the weighted integer numerator sum divided by N times five to the kth power.")),
                Paragraph(Text("The frozen RationalTangentPanel.sharp_panel_size theorem supplies the converse. "
                    + "It applies after clearing rational coordinates to a common positive integer radius. "
                    + "It requires vanishing of the real and imaginary fourth-harmonic numerator sums. "
                    + "Together the two theorems determine precisely the positive table lengths that permit simultaneous cancellation through order four."))),
            DescribeRole.Theorem))));
}
