using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming;

internal sealed class EightWordPuncturedCoverDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/EightWordPuncturedCover.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/ostergard2000classification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eight Hamming balls of radius two never cover the binary 8-cube with one point removed.",
        H("Eight radius-two balls miss two points of the 8-cube"),
        Blocks(
            Paragraph(Text(
                "Points of F_2^8 are binary words of length 8, and d_H is the Hamming distance, "
                    + "the number of coordinates in which two words differ. A ball of radius 2 "
                    + "around a word holds 1 + 8 + 28 = 37 words, and eight balls hold at most "
                    + "296 ≥ 255 words, so counting alone does not exclude a cover of F_2^8 "
                    + "minus one point.")),
            Describe.Lean(
                DescribeId.Create("eight-word-punctured-cover-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Eight words covering all points but one"),
                StatementSource.FromAuthor(Disp(Seq(Name("claim"), Sp, Leftrightarrow, Sp,
                    ClaimBody()))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The claim asks for eight words c_1, …, c_8 and a point σ such that "
                            + "every word other than σ lies within Hamming distance 2 of some "
                            + "c_i."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("eight-word-punctured-cover-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("No such eight words exist"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, ClaimBody()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "The minimum size K(8,2) of a binary code of length 8 and covering "
                            + "radius 2 is 12; Östergård and Weakley list all 277 optimal codes. "
                            + "Eight words covering every point but σ, together with σ, would "
                            + "be such a code with nine words, so the statement follows from "
                            + "that value.")),
                    Paragraph(Text(
                        "The proof here is a kernel-checked search. Translate σ to 0 and sort "
                            + "the words. For k ≤ 6 and a prefix u in F_2^k, the points with "
                            + "prefix u other than 0 must be covered, and a ball whose centre "
                            + "prefix is at distance t from u meets that fibre in at most "
                            + "V(8−k, 2−t) points, where V(m, ρ) is the number of words of "
                            + "length m of weight at most ρ. Going one coordinate at a time, the "
                            + "sorted lists of eight prefixes that pass these counting "
                            + "inequalities are listed explicitly. For each listed list and "
                            + "each of the 256 ways to extend it by one column, the certificate "
                            + "names a failing prefix pattern, or shows the extension unsorted, "
                            + "or finds it at the next level. No list survives at length 6."))),
                DescribeRole.Theorem)),
        []));

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Paren(Formula value) => Seq(Open, value, Close);

    private static Formula ClaimBody()
    {
        Formula c = F.Id("c"), i = F.Id("i"), x = F.Id("x");
        Formula cube = Seq(Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)), Caret, Grp(D(8)));
        return Paren(Seq(Exists, Sp,
            Sub(Paren(Seq(Sub(c, i), Sp, InMacro, Sp, cube)), Grp(D(1), Sp, Le, Sp, i, Sp, Le, Sp, D(8))),
            Comma, Sp, Exists, Sp, SigmaLower, Sp, InMacro, Sp, cube, Comma, Sp,
            Forall, Sp, x, Sp, InMacro, Sp, cube, Comma, Sp, x, Sp, Neq, Sp, SigmaLower, Sp,
            Rightarrow, Sp, Exists, Sp, i, Comma, Sp,
            Sub(F.Id("d"), F.Id("H")), Paren(Seq(x, Comma, Sp, Sub(c, i))), Sp, Le, Sp, D(2)));
    }
}
