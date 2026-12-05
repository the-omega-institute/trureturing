using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings;

internal sealed class JohnsonMatchingBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Johnson's Pfaffian bound for every perfect matching.",
        H("Johnson's Pfaffian bound for every perfect matching"),
        Blocks(Describe.Lean(
            DescribeId.Create("all-perfect-matchings"),
            DeclarationHandle.Create("D5/S3/Combinatorics/PerfectMatchings/JohnsonMatchingBound.johnson_conjecture_7_1"),
            H("Johnson's Pfaffian bound for every perfect matching"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/johnson2026convexpfaffian")),
            Blocks(Paragraph(Text("For every natural half-order and every perfect matching, the frozen signed Pfaffian bounds the unsigned kernel product. Write I for the positive half-line. The three kernel conditions hold on I, and StrictMono means the coordinates strictly increase. The product runs over lower endpoints of p. The matrix has the kernel entry above the diagonal, its negative transpose below it, and zero on the diagonal. The proof uses two-boundary coefficient positivity to delete an adjacent edge and then uses uncrossing and induction. The empty board has value one on both sides."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("johnson-2026-pfaffian-all-matchings"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var k = F.Id("k");
        var f = F.Id("f");
        var x = F.Id("x");
        var p = F.Id("p");
        var naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
        var reals = F.Seq(F.Mathbb, F.Grp(F.Id("R")));
        var board = Call("Fin", new Formula.Binary(F.D(2), FormulaBinaryOperator.Multiply, k));
        var positiveHalfLine = F.Id("I");
        var kernelConditions = F.Seq(
            Call("PositiveOn", f, positiveHalfLine), F.Sp, F.Land, F.Sp,
            Call("AntitoneOn", f, positiveHalfLine), F.Sp, F.Land, F.Sp,
            Call("LogConvexOn", f, positiveHalfLine), F.Sp, F.Land, F.Sp,
            Call("StrictMono", x));
        var lowerEndpoint = F.Id("a");
        var distance = new Formula.Binary(Call("x", Call("p", lowerEndpoint)),
            FormulaBinaryOperator.Subtract, Call("x", lowerEndpoint));
        var lowerEndpoints = F.Seq(lowerEndpoint, F.Sp, F.InMacro, F.Sp, Call("LowerEndpoints", p));
        var product = F.Seq(new Formula.Subscript(F.Prod, lowerEndpoints), F.Sp, Call("f", distance));
        var conclusion = Le(product, Call("Pf", Call("KernelSkew", f, x)));
        return F.Disp(All("k", naturals, All("f", new Formula.TypeArrow(reals, reals),
            All("x", new Formula.TypeArrow(board, reals), All("p", Call("P", k),
                new Formula.Logic(kernelConditions, FormulaLogicOperator.Implies, conclusion))))));
    }

    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(F.Id(name), [.. args]);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula All(string variable, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), domain, body);
}
