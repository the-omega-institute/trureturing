using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class OctarconNativeCubicPopulationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation";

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
        Formula divides = new Formula.Relation(D(1, 5, 3, 6), FormulaRelationOperator.Divides, n);
        Formula population = Call("CubicPopulation", n);
        Formula classification = new Formula.Logic(population, FormulaLogicOperator.Iff, divides);
        Formula hypotheses = And(Call("NativeList", xs),
            And(Equal(Call("PowerSum", xs, D(1)), Seq(Frac, Grp(Seq(D(1), n)), Grp(D(2)))),
                Equal(Call("PowerSum", xs, D(3)), Seq(Frac, Grp(Seq(D(2, 3), n)), Grp(D(1, 2, 8))))));
        Formula count = All("N", naturals, All("L", Call("List", rationals),
            new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, divides)));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Classify the sizes of supported native clock populations matching the first 3 retention moments.",
            H("Native clock populations through degree 3"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("octarcon-native-cubic-count"),
                    DeclarationHandle.Create(Module + ".native_cubic_count"),
                    H("Divisibility from moments 1 and 3"),
                    StatementSource.FromAuthor(Disp(count)),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("NativeList(L) means every element of L is a speed x = (q² − p²)/(q² + p²) for a reduced aperture p/q with 0 ≤ p ≤ q and q > 0. PowerSum(L,j) sums the j-th powers of the entries of L.")),
                        Paragraph(Text("For a native x = A/D, the integral circle relation A² + B² = D² implies that A³ − AD² is divisible by 12 when D is coprime to 6. Consequently (x³ − x)/12 has a denominator coprime to 6. Its sum is −41N/1536, which forces 1536 to divide N."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("octarcon-native-cubic-population-iff"),
                    DeclarationHandle.Create(Module + ".native_cubic_population_iff"),
                    H("The admissible population sizes"),
                    StatementSource.FromAuthor(Disp(All("N", naturals, classification))),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("CubicPopulation(N) requires a list of N native speeds x, each satisfying (8x − 4)² < 7. The first 3 raw power sums are N/2, 55N/192 and 23N/128, in order. For positive N, dividing each sum by N gives the corresponding equal-weight average.")),
                        Paragraph(Text("At the first positive size, the apertures and their multiplicities are 29/37 (194), 7/9 (180), 2/3 (195), 7/11 (94), 3/5 (96), 4/7 (39), 23/41 (81), 1/2 (141), 9/19 (97), 19/43 (132), 12/31 (120), 5/14 (73), 1/3 (94). They are strictly supported and give raw power sums 768, 440, 276. Concatenating copies gives every positive multiple, and the empty list gives the zero case.")),
                        Paragraph(Text("The mathematical source is the Omega Unification formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1541 ."))),
                    DescribeRole.Theorem))));
    }
}
