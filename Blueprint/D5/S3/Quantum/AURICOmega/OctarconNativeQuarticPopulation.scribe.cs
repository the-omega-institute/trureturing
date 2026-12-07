using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class OctarconNativeQuarticPopulationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation";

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
        Formula divides = new Formula.Relation(D(1, 7, 6, 9, 4, 7, 2), FormulaRelationOperator.Divides, n);
        Formula population = Call("QuarticPopulation", n);
        Formula classification = new Formula.Logic(population, FormulaLogicOperator.Iff, divides);
        Formula hypotheses = And(Call("NativeList", xs),
            And(Equal(Call("PowerSum", xs, D(2)), Seq(Frac, Grp(Seq(D(5, 5), n)), Grp(D(1, 9, 2)))),
                Equal(Call("PowerSum", xs, D(4)), Seq(Frac, Grp(Seq(D(2, 4, 4, 9), n)), Grp(D(2, 0, 4, 8, 0))))));
        Formula count = All("N", naturals, All("L", Call("List", rationals),
            new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, divides)));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Classify the sizes of supported native clock populations matching the first 4 retention moments.",
            H("Native clock populations through degree 4"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("octarcon-native-quartic-count"),
                    DeclarationHandle.Create(Module + ".native_quartic_count"),
                    H("Divisibility from moments 2 and 4"),
                    StatementSource.FromAuthor(Disp(count)),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("NativeList(L) means every element of L is a speed x = (q² − p²)/(q² + p²) for a reduced aperture p/q with 0 ≤ p ≤ q and q > 0. PowerSum(L,j) sums the j-th powers of the entries of L.")),
                        Paragraph(Text("For a native x = A/D with A² + B² = D² and D coprime to 6, the residue checks show that 12 divides AB. Therefore (x⁴ − x²)/144 equals −(AB/12)²/D⁴ and has denominator coprime to 6. Its sum is −10253N/(5 · 1769472). Since 10253 is coprime to 1769472, the population size must be divisible by 1769472."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("octarcon-native-quartic-population-iff"),
                    DeclarationHandle.Create(Module + ".native_quartic_population_iff"),
                    H("The admissible population sizes"),
                    StatementSource.FromAuthor(Disp(All("N", naturals, classification))),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("QuarticPopulation(N) requires a list of N native speeds x, each satisfying (8x − 4)² < 7. The first 4 raw power sums are N/2, 55N/192, 23N/128 and 2449N/20480, in order. For positive N, dividing each sum by N gives the corresponding equal-weight average.")),
                        Paragraph(Text("At the first positive size, the apertures and their multiplicities are 7/9 (460148), 3/4 (30850), 2/3 (149526), 4/7 (394533), 1/2 (200234), 11/23 (224800), 6/17 (173225), 1/3 (136156). They are strictly supported and give raw power sums 884736, 506880, 317952, 1057968/5. Concatenating copies gives every positive multiple, and the empty list gives the zero case.")),
                        Paragraph(Text("The mathematical source is the Omega Unification formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1546 ."))),
                    DescribeRole.Theorem))));
    }
}
