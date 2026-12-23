using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SquareTilings;

internal sealed class SquareTilingLimitDocument : IScribeDocumentDefinition
{
    private const string Result =
        "D5/S3/Combinatorics/SquareTilings/SquareTilingLimit.gkw_square_tiling_constant";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/deng2026dimensionboundedpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized logarithm of the number of square tilings of the binary cube has the GKW limit.",
        H("The second-order constant for square tilings"),
        Blocks(Describe.Lean(
            DescribeId.Create("gkw-square-tiling-constant"), DeclarationHandle.Create(Result),
            H("The square-tiling limit"),
            StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromLiterature(Source),
            Blocks(
                Paragraph(Text("Let f(d) count the partitions of the binary d-cube into coordinate subcubes with exactly two free coordinates. The limit takes d to infinity over the natural numbers, divides the natural logarithm of f(d) by the power of two with exponent d minus one, and subtracts the natural logarithm of d.")),
                Paragraph(Text("The upper bound exposes the tile of each vertex in a random priority order and estimates the resulting conditional entropy. For the lower bound, independently mark available squares in each round, remove the vertices incident to every mark, and retain the isolated marked squares in the packing. Weight the histories by their conditional probabilities and count the distinct partial tilings after accounting for their possible labels and the discarded marks. Group the partial tilings by their uncovered vertices. Four copies with the same uncovered set are filled in dimension d plus two by squares through the four copies of each uncovered vertex.")),
                Paragraph(Text("Guo, Kuang and Wang ask for this constant in Section 8 after Problem 8.1. Zixuan He obtains it in Theorem 2 by a random greedy lower bound. Jinghua Deng obtains a quantitative error term in Theorem 1.4 using a weighted reflection argument."))),
            DescribeRole.Theorem))));

    private static Formula Par(Formula value) => Seq(Open, value, Close);

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);

    private static Formula Statement()
    {
        var d = F.Id("d");
        var squares = Call("f", d);
        var divisor = new Formula.Power(D(2), Subtract(d, D(1)));
        var normalized = Subtract(new Formula.Fraction(Call("log", squares), divisor), Call("log", d));
        var sequence = Seq(Named("fun"), Sp,
            Par(Seq(d, Sp, Colon, Sp, Mathbb, Grp(F.Id("N")))), Sp, Mapsto, Sp, normalized);
        var limit = new Formula.Fraction(Seq(Minus, Par(Add(D(3), Call("log", D(2))))), D(2));
        return Call("Tendsto", Par(sequence), Named("atTop"),
            Par(Seq(Mathcal, Grp(F.Id("N")), Par(limit))));
    }
}
