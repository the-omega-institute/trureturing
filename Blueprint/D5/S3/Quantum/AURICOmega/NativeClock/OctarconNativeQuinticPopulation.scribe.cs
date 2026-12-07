using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class OctarconNativeQuinticPopulationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/NativeClock/OctarconNativeQuinticPopulation";

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    public DocumentDefinition Create()
    {
        Formula n = F.Id("N");
        Formula xs = F.Id("L");
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula rationals = Seq(Mathbb, Grp(F.Id("Q")));
        Formula divides = new Formula.Relation(D(4, 9, 5, 4, 5, 2, 1, 6), FormulaRelationOperator.Divides, n);
        Formula population = Call("QuinticPopulation", n);
        Formula classification = new Formula.Logic(population, FormulaLogicOperator.Iff, divides);
        Formula PowerSum(byte order, Formula numerator, Formula denominator) =>
            Equal(Call("PowerSum", xs, D(order)), Seq(Frac, Grp(numerator), Grp(denominator)));
        Formula hypotheses = And(Call("NativeList", xs),
            And(PowerSum(1, n, D(2)),
                And(PowerSum(2, Seq(D(5, 5), n), D(1, 9, 2)),
                    And(PowerSum(3, Seq(D(2, 3), n), D(1, 2, 8)),
                        And(PowerSum(4, Seq(D(2, 4, 4, 9), n), D(2, 0, 4, 8, 0)),
                            PowerSum(5, Seq(D(2, 0, 3, 5), n), D(2, 4, 5, 7, 6)))))));
        Formula count = All("N", naturals, All("L", Call("List", rationals),
            new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, divides)));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Classify the sizes of supported native clock populations matching the first five retention moments.",
            H("Native clock populations through degree five"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("octarcon-native-quintic-count"),
                    DeclarationHandle.Create(Module + ".native_quintic_count"),
                    H("Divisibility from the first five moments"),
                    StatementSource.FromAuthor(Disp(count)),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("NativeList(L) means every element of L is a speed x = (q² − p²)/(q² + p²) for a reduced aperture p/q with 0 ≤ p ≤ q and q > 0. PowerSum(L,j) sums the j-th powers of the entries of L.")),
                        Paragraph(Text("Write J(x) = x(x − 1)(x + 1)²(x + 4). The common denominator D of the circle legs is a unit modulo 32. On the normalized circle modulo 32, J vanishes. Thus J(x)/32 has denominator coprime to 2 and 3, and its raw sum is −18125N/262144. This forces 2¹⁸ to divide N.")),
                        Paragraph(Text("Write G(x) = x(x² − 1)(x² − 4). For a reduced aperture p/q, the denominator p² + q² is a unit modulo 7, since the only sum of two squares vanishing modulo 7 has both legs zero. The normalized circle has clock coordinate in {0, ±1, ±2}, so G(x)/7 has denominator coprime to 7. The sum of G is 29107N/24576, which forces 7 to divide N. All five raw target moments have denominators coprime to 7.")),
                        Paragraph(Text("The fourth-moment count also forces 3³ to divide N. Together these prime-power conditions give 49545216 = 2¹⁸ · 3³ · 7."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("octarcon-native-quintic-population-iff"),
                    DeclarationHandle.Create(Module + ".native_quintic_population_iff"),
                    H("The admissible population sizes"),
                    StatementSource.FromAuthor(Disp(All("N", naturals, classification))),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("QuinticPopulation(N) requires a list of N native speeds x, each satisfying (8x − 4)² < 7, the interior of the interval with endpoints (4 ± √7)/8. The first five raw power sums are N/2, 55N/192, 23N/128, 2449N/20480 and 2035N/24576, in order. For positive N, dividing each sum by N gives the corresponding equal-weight average.")),
                        Paragraph(Text("The witness at the least quartic population size uses eight aperture types. That size is 1769472, which is 5 modulo 7. The quintic minimum uses the following thirteen distinct positive apertures, with their multiplicities in parentheses. 27/34 (9371812), 7/9 (1328204), 37/49 (76754), 11/16 (1307867), 2/3 (1463656), 15/23 (6532392), 31/53 (6394006), 4/7 (1669713), 21/38 (3775853), 1/2 (2402956), 3/7 (5422842), 2/5 (4948239), 1/3 (4850922).")),
                        Paragraph(Text("For each listed aperture, its native clock speed lies strictly inside the support interval. Counting each speed with the indicated multiplicity, the power sums in degrees 0 through 5 are 49545216, 24772608, 14192640, 8902656, 29623104/5 and 4102560. Concatenating copies gives every positive multiple, and the empty list gives the zero case.")),
                        Paragraph(Text("The mathematical source is the Omega Unification formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1548 . The exact table and residue arguments are given at https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7430806946 ."))),
                    DescribeRole.Theorem))));
    }
}
