using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class TripleFloorsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleFloors";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict floors for the tabulated triple spectra and the mixed pair.",
        H("Strict return floors for complete graph products"),
        Blocks(
            Paragraph(Text("The squared modulus of the normalized spectrum is a Chebyshev expression in the cosine of time multiplied by the common frequency stride. The replay subtracts the squared proposed floor and expresses the result as an integer polynomial after multiplying by a positive scale. Integer coefficient checks after homogeneous substitutions certify positivity on a rational partition of the cosine interval, with the right endpoint checked separately.")),
            Paragraph(Text("R is the list of 62 certified triple rows. Each row r records the shifted orders O(r), a positive denominator Q(r), and the degree and two endpoint evaluations of the replay polynomial. V and A give the vertex set and diagonal return amplitude of the direct product, with parameters equal to the graph orders minus one.")),
            Describe.Lean(
                DescribeId.Create("triple-floor-of-replay"),
                DeclarationHandle.Create(Module + ".triple_floor_of_replay"),
                H("Strict triple return floor"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Forall, F.Sp, F.Id("a"), F.Comma, F.Id("b"), F.Comma, F.Id("c"), F.Sp,
                    F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp,
                    Quantify("r", F.Id("R")), Call("O", F.Id("r")), F.Sp, F.Eq, F.Sp,
                    F.Seq(F.Open, F.Id("a"), F.Comma, F.Id("b"), F.Comma, F.Id("c"), F.Close),
                    F.Sp, F.Rightarrow, F.Sp,
                    Floor(Call("Q", F.Id("r")), F.Id("a"), F.Id("b"), F.Id("c"))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The row denominator supplies the bound for every vertex and real time."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pair23-strict-floor"),
                DeclarationHandle.Create(Module + ".pair23_strict_floor"),
                H("Strict return floor for orders three and four"),
                StatementSource.FromAuthor(F.Disp(Floor(F.D(9), F.D(2), F.D(3)))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The degree-nine replay for this pair gives the strict bound at every vertex and real time."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Quantify(string name, Formula domain) =>
        F.Seq(F.Forall, F.Sp, F.Id(name), F.Sp, F.InMacro, F.Sp, domain, F.Comma, F.Sp);

    private static Formula Floor(Formula denominator, params Formula[] orders) =>
        F.Seq(Quantify("u", Call("V", orders)),
            Quantify("t", F.Seq(F.Mathbb, F.Grp(F.Id("R")))),
            new Formula.Fraction(F.D(1), denominator), F.Sp, F.Lt, F.Sp,
            new Formula.Norm(Call("A", [.. orders, F.Id("u"), F.Id("t")])));
}
