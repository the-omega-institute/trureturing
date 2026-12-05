using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.BinomialBases;

internal sealed class BellSkanderaRankTwoDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/muwelker2026realrooted");

    private static readonly Formula A = F.Id("a");
    private static readonly Formula B = F.Id("b");
    private static readonly Formula R = F.Id("r");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula P3 = new Formula.Subscript(F.Id("p"), D(3));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rank-two Kruskal–Katona bound for real-rooted integer polynomials.",
        H("The rank-two bound for real-rooted polynomials"),
        Blocks(
            Describe.Lean(DescribeId.Create("bell-skandera-rank-two"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/BinomialBases/BellSkanderaRankTwo.coeff_three_le_rankTwo"),
                H("The cubic coefficient threshold"),
                StatementSource.FromAuthor(Disp(Seq(new Formula.Subscript(F.Id("c"), D(3)),
                    Leq, Sp, Choose(A, 3), Plus, Choose(B, 2)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let f be a polynomial of degree d with constant coefficient 1, "
                        + "positive integer coefficients through degree d, and all roots real. Write "
                        + "c₂ = choose(a, 2) + b with 0 ≤ b < a. The conclusion holds for any such "
                        + "digits. Here C(u,v) denotes the binomial coefficient. In degrees below three the cubic coefficient is zero.")),
                    Paragraph(Text("For d ≥ 3, reverse the polynomial, negate its roots λⱼ, and count "
                        + "them with multiplicity. Vieta identifies their elementary symmetric sums "
                        + "with the coefficients of f. Newton's inequalities give log-concavity of "
                        + "cⱼ/choose(d, j). A decrease below one would persist to the leading "
                        + "coefficient, which is at least one. Thus d ≤ a. The first adjacent "
                        + "inequality gives n = c₁ ≥ a and forces n ≥ a + 1 if b > 0.")),
                    Paragraph(Text("The next adjacent Newton inequality gives "
                        + "3(d − 1)n c₃ ≤ 2(d − 2)c₂². Use d ≤ a to replace (d − 2)/(d − 1) "
                        + "by (a − 2)/(a − 1). For b = 0 the resulting bound is choose(a, 3). "
                        + "For n ≥ a + 2 and a = 3 it is at most 5/3, so c₃ ≤ 1. For a ≥ 4, "
                        + "put A₀ = choose(a, 2) and B₀ = choose(a, 3). Cauchy–Schwarz applied to "
                        + "A₀ + b = (A₀ + 1/2) + (b − 1/2) bounds "
                        + "(B₀ + choose(b, 2))/(A₀ + b)² below by "
                        + "(B₀ − 1/8)/(A₀² + A₀ + 2B₀). This lower bound is at least "
                        + "2(a − 2)/(3(a − 1)(a + 2)).")),
                    Paragraph(Text("At n = a + 1, put r = a − b, δ = n − d and yⱼ = λⱼ − 1. "
                        + "For the power sums pₖ of the λⱼ, Newton's identities give p₂ = n + 2r "
                        + "and p₃ − n = 3(c₃ − choose(n, 3) + nr). The sum of the yⱼ² is "
                        + "S = 2r − δ, and p₃ − n = 6r − δ plus the sum of the yⱼ³. "
                        + "Each yⱼ ≤ √S, so the signed cube sum is at most S√S. Since δ ≥ 1 "
                        + "and r ≥ 1, this is at most (2r − 1)(r + 2)/2. Subtracting this "
                        + "majorant from 3r(r − 1)/2 + 4 gives ((r − 3)² + 1)/2 > 0.")),
                    Paragraph(Text("Consequently the power sums satisfy "), Math(Gap()),
                        Text(". Both p₃ − n and 3r(r + 3)/2 are integer multiples of three. "
                            + "The strict inequality permits rounding to the latter value. "
                            + "Dividing that inequality by three and using the Newton identity gives c₃ ≤ choose(n, 3) − r(2a − r − 1)/2, which equals the stated bound.")),
                    Paragraph(Text("The first c₂ colex edges are a clique on a vertices and b edges "
                        + "incident to the next vertex. Their triangles are exactly the first "
                        + "choose(a, 3) + choose(b, 2) colex triples. The bound places the first "
                        + "c₃ colex triples in this graph. Deleting vertex 1 from each of these "
                        + "triples that contains it gives distinct edges avoiding vertex 1. "
                        + "Counting these two families by their binomial blocks gives h₂ ≤ g₂ "
                        + "in Mu and Welker's recursive decomposition."))),
                DescribeRole.Theorem))));

    private static Formula Choose(Formula n, byte k) =>
        new Formula.Apply(F.Id("C"), [n, D(k)]);

    private static Formula Gap() => Seq(P3, Minus, N, Lt,
        new Formula.Fraction(Seq(D(3), R, Open, R, Plus, D(3), Close), D(2)),
        Plus, D(3));
}
