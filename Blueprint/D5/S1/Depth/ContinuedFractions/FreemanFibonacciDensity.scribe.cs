using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Depth.ContinuedFractions;

internal sealed class FreemanFibonacciDensityDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/freeman2017generalized");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Freeman’s block-coded Fibonacci word has m-palindromic density equal to the reciprocal golden ratio.",
        H("Freeman’s Fibonacci Palindromic Density"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("freeman-fibonacci-density"),
                DeclarationHandle.Create(
                    "D5/S1/Depth/ContinuedFractions/FreemanFibonacciDensity.goldenDigit_density"),
                H("The Fibonacci equality in Conjecture 7.1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For positive integers m, r and s with r ≠ s, replace the two letters of "
                        + "the Fibonacci word beginning a,b,a,a,b by (mr,r) and (ms,s), respectively. "
                        + "The resulting sequence is Freeman’s F(m,r,s). The density uses the "
                        + "upper limsup of the ratios of consecutive positive qualifying lengths "
                        + "in their complete increasing enumeration. The reciprocal golden ratio is "
                        + "1/φ, where φ = (1+√5)/2.")),
                    Paragraph(Text(
                        "The finite continued-fraction matrix criterion is q = m·u for off-diagonal "
                        + "entries q and u. Weighted transposition reverses the order of the two-digit "
                        + "blocks while preserving each block matrix. Matrix injectivity and r ≠ s "
                        + "therefore identify the even qualifying prefixes with palindromic "
                        + "prefixes of the underlying Fibonacci word. The frozen theorem "
                        + "goldenWord_palindromic_prefix_iff gives their positive block lengths "
                        + "Fib(Q+2) − 2 for Q ≥ 2.")),
                    Paragraph(Text(
                        "For m > 1, an odd prefix has upper-right entry 1 modulo m, which "
                        + "rules out q = m·u. For m = 1, the letters are doubled. In an odd "
                        + "palindrome of length at least three, the last complete doubled pair "
                        + "reflects to positions 1 and 2 in zero-based indexing. Those digits "
                        + "are r and s, which are distinct. The singleton qualifies.")),
                    Paragraph(Text(
                        "Index the even lengths by j ≥ 0, starting at 2. The exact ratio of "
                        + "consecutive even lengths is")),
                    new DocumentBlock.DisplayFormula(Disp(Seq(
                        new Formula.Fraction(EvenLength(4), EvenLength(5)), Eq,
                        new Formula.Fraction(CoreLength(4), CoreLength(5))))),
                    Paragraph(Text(
                        "This ratio converges to 1/φ. When m = 1, the initial length 1 adds "
                        + "the single ratio 1/2 before the even-length ratios. Thus the full "
                        + "ratio sequence converges to 1/φ in both cases, giving the upper limsup."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("freeman-fibonacci-palindromic-density"),
                    ResolutionKind.Proved)))));

    private static Formula CoreLength(byte offset) => Seq(
        Operatorname, Grp(F.Id("Fib")), Open, F.Id("j"), Plus, D(offset), Close, Minus, D(2));

    private static Formula EvenLength(byte offset) => Seq(D(2), Open, CoreLength(offset), Close);
}
