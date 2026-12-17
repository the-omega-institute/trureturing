using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class HouZhaoTernaryPlaneRangeDocument : IScribeDocumentDefinition
{
    private const string Result = "D5/S3/Arith/Additive/HouZhaoTernaryPlaneRange.ternary_plane_range";
    private const string ProblemSlug = "hou-zhao-2026-ternary-plane-code-range";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/hou2026sumfreedom");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The joint range of dimension and minimum nonzero weight for the Hou–Zhao ternary-plane code "
            + "is exactly {(4, 4), (4, 5), (5, 4)}.",
        H("The Hou–Zhao code range on the ternary plane"),
        Blocks(Describe.Lean(
            DescribeId.Create("ternary-plane-range"),
            DeclarationHandle.Create(Result),
            H("Attainable dimension and minimum-weight pairs"),
            StatementSource.FromAuthor(Disp(RangeFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Hou and Zhao ask in v1, §4.2, printed p. 14, immediately after "
                    + "Theorem 4.6, \"If the dimension k and the minimum weight d of C_s(f) depend "
                    + "on the sum-free function f, what are the ranges for k and d?\" Version 2 "
                    + "retains the code definition in (4.7) and Theorem 4.6 and omits the question "
                    + "paragraph. The theorem here fixes (q, n, s) = (3, 2, 1) and ranges over every "
                    + "first-order sum-free map from the ternary plane to itself, including maps with "
                    + "redundant function-coordinate rows.")),
                Paragraph(Text("First-order sum-freedom requires a nonzero vector sum on every affine "
                    + "line. The original code is the kernel of the five rows 1, x, y, h₁, h₂ "
                    + "evaluated on all nine points. The two source definitions use this same parity "
                    + "kernel. The parameter k is a natural number and is the dimension of the "
                    + "kernel over the ternary field. The parameter d is an extended natural number "
                    + "and is the infimum of the Hamming weights of nonzero kernel words.")),
                Paragraph(Text("Rank–nullity gives dimension at least four. The constant row excludes "
                    + "weight one. At weight two it forces opposite coefficients, so the two linear "
                    + "rows would force the two support points to coincide. At weight three the "
                    + "constant row forces equal nonzero coefficients in the ternary field. The "
                    + "linear rows then force the three support points to form an affine line, and "
                    + "the two function rows would force the sum on that line to vanish.")),
                Paragraph(Text("Shorten on r coordinates by requiring them to be zero. The code loses "
                    + "at most r dimensions, and the remaining words retain their weights when "
                    + "those coordinates are deleted. In an m-dimensional subspace of the shortened "
                    + "code, each remaining coordinate is nonzero on at most 2·3^(m−1) words. "
                    + "Counting the total weight gives (3^m−1)δ ≤ (9−r)·2·3^(m−1) for a lower "
                    + "weight bound δ on nonzero words. The choices (m, r, δ) = (2, 4, 4), "
                    + "(3, 1, 6), and (3, 2, 5) exclude dimension at least six, distance at least "
                    + "six, and distance at least five in dimension five, respectively.")),
                Paragraph(Text("The split square (x², y²) attains (4, 4). Its weight-four word has "
                    + "coefficients 1, 2, 2, 1 at (0, 0), (0, 1), (1, 0), (1, 1), respectively, "
                    + "and vanishes elsewhere. The extension-field square (x²−y², 2xy) has no "
                    + "nonzero word of weight below five, so the upper exclusions give (4, 5). "
                    + "The norm map (x²+y², 0) has dimension five and therefore attains (5, 4). "
                    + "All three maps have nonzero sums on every affine line."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(ProblemSlugRef.Create(ProblemSlug), ResolutionKind.Proved)))));

    private static Formula RangeFormula()
    {
        var k = F.Id("k");
        var d = F.Id("d");
        var h = F.Id("h");
        var field = Call("ZMod", D(3));
        var point = new Formula.TypeArrow(Call("Fin", D(2)), field);
        var map = new Formula.TypeArrow(Paren(point), Paren(point));
        var witness = Bind(FormulaQuantifier.Exists, "h", map,
            And(Call("SumFree", field, D(1), h),
                And(Equal(Call("codeDim", D(2), D(1), h), k),
                    Equal(Call("minimumWeight", field, D(2), D(1), h), d))));
        var pair = Pair(k, d);
        var possibilities = Or(Equal(pair, Pair(D(4), D(4))),
            Or(Equal(pair, Pair(D(4), D(5))), Equal(pair, Pair(D(5), D(4)))));
        var iff = new Formula.Logic(Paren(witness), FormulaLogicOperator.Iff, Paren(possibilities));
        var nat = new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
        var enat = new Formula.NamedConstant(FormulaIdentifier.Create("ENat"));
        return Bind(FormulaQuantifier.ForAll, "k", nat,
            Bind(FormulaQuantifier.ForAll, "d", enat, iff));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula Pair(Formula first, Formula second) => Paren(Seq(first, Comma, Sp, second));
}
