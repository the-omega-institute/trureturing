using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyEqualCutEndpointAssignmentDocument : IScribeDocumentDefinition
{
    private const string Declaration =
        "D5/S3/Analytic/Fourier/CauchyEqualCutEndpointAssignment.endpoint_assignment_minimum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite endpoint assignments at the equal Cauchy cut.",
        H("Minimum aperture degree of a finite endpoint assignment"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-equal-cut-endpoint-assignment-minimum"),
            DeclarationHandle.Create(Declaration),
            H("Reverse assignments and the closed exponent"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix a natural rank n. The lists S, R, and C are strictly increasing maps "
                    + "from Fin(n) to the natural numbers. They enumerate the selected channels, "
                    + "row offsets, and column offsets. The permutations σ and τ assign a "
                    + "selected channel position to each row and column offset. The map I "
                    + "is the zero-based index, and ρ is reversal on Fin(n).")),
                Paragraph(Text(
                    "Write A(S,R,C,σ,τ) for the assignment cost. A channel i has "
                    + "level m(i) = floor(i/3) and reduced slope g(i) = floor(2i/3). "
                    + "Each level contains L, U, O in this order, with reduced slopes "
                    + "2m, 2m, 2m+1. The cost is twice the sum of selected levels, plus "
                    + "the sum of R(a)(1+g(S(σ(a)))) and the sum of C(a)(1+g(S(τ(a)))). "
                    + "The added 1 on each side restores the degree of the outer offset factor.")),
                Paragraph(Text(
                    "E(R,C) sums R(a) − a and C(a) − a over all positions a. "
                    + "L(S) is the sum of selected levels minus the sum of levels of the "
                    + "first n channels. These differences are nonnegative because each "
                    + "strictly increasing natural list dominates I pointwise.")),
                Paragraph(Text(
                    "For n = 3j+s with s in {0,1,2}, the closed exponent N(n) is "
                    + "3j(j+1)(2j−1), j(6j²+9j+1), or 6j³+15j²+9j+2, respectively. "
                    + "The degree is zero at the empty rank. The bound includes each unit "
                    + "of offset excess and twice each unit of selected level excess.")),
                Paragraph(Text(
                    "Mathlib's rearrangement inequality gives the two reverse assignments, "
                    + "since the offset lists increase and the reversed slopes decrease weakly. "
                    + "Comparing the reversed weights and levels with the first n channels "
                    + "gives the excess bound. With both offsets initial, appending a channel "
                    + "moves each prior channel up one offset and introduces the new channel "
                    + "at offset zero. The sum of reduced slopes obeys "
                    + "sum(g(i), i < n) + 2j = 3j²+2js. This gives the successive degree "
                    + "difference 6j²+4j+4js+2s, yielding the three formulas from degree zero.")),
                Paragraph(Text(
                    "The result concerns the degree of assignment terms in equation (22) "
                    + "and the exponent in equation (5). Signed sums over tied endpoint "
                    + "selections, exceptional cancellations, and operator expansions "
                    + "require the analytic channel coefficients of the source. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10442#issuecomment-7699643977"))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Statement()
    {
        var n = F.Id("n");
        var channels = F.Id("S");
        var rows = F.Id("R");
        var cols = F.Id("C");
        var reverse = Rho;
        var rowPerm = SigmaLower;
        var colPerm = Tau;
        var initial = F.Id("I");
        var minimum = Call("A", channels, rows, cols, reverse, reverse);
        var exponent = Call("N", n);
        return Seq(exponent, Plus, Call("E", rows, cols), Plus, Multiply(D(2), Call("L", channels)),
            Sp, Le, Sp, minimum, Sp, Le, Sp, Call("A", channels, rows, cols, rowPerm, colPerm),
            Comma, Quad, Call("A", initial, initial, initial, reverse, reverse), Sp, Eq, Sp, exponent);
    }
}
