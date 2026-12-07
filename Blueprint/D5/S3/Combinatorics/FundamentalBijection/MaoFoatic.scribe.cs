using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FundamentalBijection;

internal sealed class MaoFoaticDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/mao2026foatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first two conjectured telescoping functions in Mao's Table 4 work pointwise at every positive size.",
        H("Mao's Foatic telescoping identities"),
        Blocks(
            Paragraph(Text("The paper uses positions and values 1 through N. Lean represents size N as n + 1 and uses Fin (n + 1), with the paper label given by the value plus one. This includes the singleton permutation.")),
            Node("mao-foata-forward", "Reading the canonical cycles", "oneLine_foataForward",
                "Rotate each cycle so its largest element comes first, retain singleton cycles, and put the cycles in increasing order of their maxima. The forward one-line word is their concatenation."),
            Node("mao-foata-record-successor", "The inverse at each letter", "label_inverseAt",
                "Cut the word before each left-to-right maximum. The successor of a letter is the next letter in its block or the first letter of that block at its end. The result agrees on every letter with the repository's record-successor function."),
            Node("mao-foata-inverse-evaluation", "Evaluating the inverse permutation", "foataInverse_apply",
                "The inverse permutation evaluates at a letter by using the record-cut successor."),
            Node("mao-foata-inverse-left", "Cutting the canonical word", "foataInverse_foataForward",
                "Every cycle maximum starts a record block and every other letter in that block lies below its maximum. Following the block successors reconstructs the original permutation."),
            Node("mao-foata-inverse-right", "Reading the recovered cycles", "foataForward_foataInverse",
                "The forward map is injective and therefore surjective on the finite permutation type. Applying it to the record-cut inverse recovers every permutation word."),
            Node("mao-foata-complement", "Complementing values", "oneLine_complement",
                "On the paper's labels, complement replaces each value a by N + 1 minus a and keeps its position."),
            Node("mao-foata-reversal", "Reversing positions", "oneLine_reversal",
                "Reversal reads the one-line word backwards and keeps its values."),
            Paragraph(Text("For tau C, apply the Foata map, complement the values, apply the inverse Foata map, and complement the values again. For tau R, use one-line reversal in both places.")),
            Node("mao-foata-table4-row1", "Row 1, complement–complement", "table4_row1",
                "The canonical word ends in N exactly when the input fixes N. Complementing it sends that final N to 1. The inverse then sends 1 to N, and the outer complement turns this into a fixed point at 1.",
                StatementSource.FromAuthor(Identity(false)),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mao-2026-foatic-telescoping"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Prefix + "table4_row2")])),
            Node("mao-foata-table4-row2", "Row 2, reversal–reversal", "table4_row2",
                "The canonical word starts in 1 exactly when the input fixes 1. Reversing it moves 1 to the final position. The inverse then sends 1 to N, and the outer reversal turns this into a fixed point at N.",
                StatementSource.FromAuthor(Identity(true))),
            Paragraph(Text("In each row, subtract the value of the proposed function at the Foatic image from its value at the input. Summing this pointwise identity around an orbit cancels the differences and gives average zero."))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        StatementSource? statement = null, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            statement ?? StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem, resolution);

    private static Formula Identity(bool reversal)
    {
        var n = F.Id("N");
        var permutation = Pi;
        var row = reversal ? n : D(1);
        var action = new Formula.Apply(new Formula.Subscript(Tau, F.Id(reversal ? "R" : "C")), [permutation]);
        Formula Fix(Formula index, Formula argument) =>
            new Formula.Apply(new Formula.Subscript(F.Id("fix"), index), [argument]);
        Formula Difference(Formula x, Formula y) =>
            new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
        var left = Difference(Fix(D(1), permutation), Fix(n, permutation));
        var right = reversal
            ? Seq(Minus, Fix(row, permutation), Minus, Open, Minus, Fix(row, action), Close)
            : Difference(Fix(row, permutation), Fix(row, action));
        return Disp(Seq(Forall, Sp, n, Sp, Ge, Sp, D(1), Comma, Sp,
            Forall, Sp, permutation, Sp, InMacro, Sp, new Formula.Subscript(F.Id("S"), n), Comma, Sp,
            new Formula.Relation(left, FormulaRelationOperator.Equal, right)));
    }
}
