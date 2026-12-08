using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FundamentalBijection;

internal sealed class MaoFoaticRowFiveDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/FundamentalBijection/MaoFoaticRowFive.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/mao2026foatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mao's proposed first fixed-point telescoping function for inversion–rotation works at every positive size.",
        H("Mao's Foatic telescoping identity for inversion–rotation"),
        Blocks(
            Paragraph(Text("The paper uses labels 1 through N. Lean uses Fin (n + 1), with N equal to n + 1 and each paper label one more than its Lean index.")),
            Describe.Lean(DescribeId.Create("mao-foata-inversion-rotation"),
                DeclarationHandle.Create(Prefix + "inversionRotation"), H("The inversion–rotation action"),
                StatementSource.FromAuthor(ActionFormula()), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Apply the canonical Foata map, invert the resulting one-line permutation, apply the inverse Foata map, and then rotate by reversing the positions and complementing the values."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("mao-foata-table4-row5"),
                DeclarationHandle.Create(Prefix + "table4_row5"), H("Row 5 of Table 4"),
                StatementSource.FromAuthor(Identity()), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Rotation exchanges the first and last labels in the fixed-point condition. The canonical Foata word ends in N exactly when the original permutation fixes N, and inversion of a permutation preserves its fixed points. Thus the Foatic image fixes 1 exactly when the input fixes N. The differences telescope around each orbit to give average zero."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mao-2026-foatic-table4-row5"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create("D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row5_caption")]))),
        []));

    private static Formula Quantified(Formula body) =>
        Disp(Seq(Forall, Sp, F.Id("N"), Sp, Ge, Sp, D(1), Comma, Sp, Forall, Sp, Pi, Sp,
            InMacro, Sp, new Formula.Subscript(F.Id("S"), F.Id("N")), Comma, Sp, body));

    private static Formula ActionFormula()
    {
        var rotation = Seq(F.Id("Q"), Caret, Grp(D(2)));
        var inverseFoata = Seq(F.Id("F"), Caret, Grp(Minus, D(1)));
        var composition = Seq(Open, rotation, Sp, Circ, Sp, inverseFoata, Sp, Circ, Sp,
            F.Id("I"), Sp, Circ, Sp, F.Id("F"), Close);
        return Quantified(new Formula.Relation(new Formula.Apply(Tau, [Pi]),
            FormulaRelationOperator.Equal, Seq(composition, Open, Pi, Close)));
    }

    private static Formula Identity()
    {
        Formula Fix(Formula index, Formula argument) =>
            new Formula.Apply(new Formula.Subscript(F.Id("fix"), index), [argument]);
        Formula Difference(Formula x, Formula y) =>
            new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
        var first = Fix(D(1), Pi);
        var left = Difference(first, Fix(F.Id("N"), Pi));
        var right = Difference(first, Fix(D(1), new Formula.Apply(Tau, [Pi])));
        return Quantified(new Formula.Relation(left, FormulaRelationOperator.Equal, right));
    }
}
