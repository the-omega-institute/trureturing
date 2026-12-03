using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class FiveRotorThroatClockDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can an unsigned throat reading still tell how many times a prime rotor turned?",
        H("The exact clock in a five-rotor throat reading"),
        Blocks(
            Paragraph(Text("The prime-five quaternion [1:2:0:0] acts on the jk plane by multiplication by (−3+4i)/5. After n turns write A+iB=(−3+4i)ⁿ. Conjugation preserves the plane norm, and A²+B²=25ⁿ follows by multiplying norms. The ordered squared components swap when the two orthogonal endpoint lines are exchanged. The symmetric throat fidelity from their unsigned amplitude ratio has value F=1/2+|AB|/25ⁿ, also on the coordinate axes by continuity.")),
            Describe.Lean(DescribeId.Create("five-rotor-throat-clock"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/FiveRotorThroatClock.reduced_throat_denominator"),
                H("The reduced denominator determines the turn count"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("den"), Open, F.Id("F"), Open, F.Id("n"), Close, Close, Sp, Eq, Sp, D(2), Sp, Times, Sp, D(2,5), Caret, F.Id("n"), Comma, Sp,
                    F.Id("F"), Open, F.Id("m"), Close, Sp, Eq, Sp, F.Id("F"), Open, F.Id("n"), Close, Sp, Leftrightarrow, Sp, F.Id("m"), Sp, Eq, Sp, F.Id("n")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Put D=25ⁿ and M=|AB|. The fidelity in a common denominator is (D+2M)/(2D). At n=0 it is 1/2. After the first turn the coordinate residues modulo five are (2,4). The integer update (A,B)↦(−3A−4B,4A−3B) exchanges (2,4) with (3,1) modulo five. Both residues remain nonzero, so five divides neither M nor the numerator for every positive turn count. The numerator is odd because D is odd. These two primes account for every factor of 2D, giving the exact reduced denominator. Equal rational readings then imply equal powers of 25, hence equal turn counts.")),
                    Paragraph(Text("The first two readings are 1/2 at n=0 and 49/50 at n=1. Swapping the coordinate order preserves the throat value at every turn. A reader keeping both ordered squared components distinguishes the two lines because their integer squares sum to the odd number 25ⁿ. The model in the source experiment combines a chosen rotated plane, unsigned measurement and discrete sampling schedule. Its clock recovery uses exact rational values. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7356430763"))),
                DescribeRole.Theorem))));
}
