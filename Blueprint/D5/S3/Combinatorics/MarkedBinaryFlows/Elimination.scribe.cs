using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MarkedBinaryFlows;

internal sealed class EliminationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact integer background elimination for marked binary flows.",
        H("Signed sums on marked binary spaces"),
        Blocks(
            Paragraph(Text("Let V be a finite binary vector space and B a symmetric bilinear form. "
                + "The integer character sends zero to one and one to minus one. The phase of two "
                + "flows x and y is B(x,x)+B(y,y)+B(x,y), computed in the binary field.")),
            Describe.Lean(DescribeId.Create("binary-background-sum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.background_eq"),
                H("The unmarked sum"), StatementSource.FromAuthor(Disp(
                    Equal(App("background", V("B")), Factor(V("V"), V("B"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every symmetric pairing the sum of the integer character "
                    + "over both flow variables is minus two raised to the sum of the dimension of "
                    + "V and the dimension of the radical of B. Character orthogonality gives the "
                    + "absolute value. Rotation of a pair to (y,x+y) partitions the negative terms "
                    + "into triples and determines the sign modulo three."))), DescribeRole.Theorem),
            Paragraph(Text("Now fix a background subspace K. A coefficient is the integer sum over "
                + "two affine cosets. Call a coset surviving if it meets the orthogonal complement "
                + "of K. For surviving cosets choose a representative in that complement.")),
            Describe.Lean(DescribeId.Create("marked-coset-coefficient"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.marked_fiber_eq"),
                H("Coefficient of a pair of cosets"), StatementSource.FromAuthor(Disp(
                    Equal(App("fiber", V("B"), V("K"), V("x"), V("y")),
                        App("IfThenElse", App("BothCosetsSurvive", V("K"), V("x"), V("y")),
                            App("Mul", App("OrthogonalLiftSign", V("x"), V("y")),
                                Factor(V("K"), App("Restrict", V("B"), V("K")))), Num(0))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If either coset has no orthogonal representative, its "
                    + "coefficient is zero. Otherwise it is the sign of the phase of the two chosen "
                    + "orthogonal lifts times the unmarked factor for B restricted to K. Translating "
                    + "by a radical vector pairs opposite signs in each vanishing coefficient."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-marked-elimination"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.weighted_marked_elimination"),
                H("Elimination for arbitrary weights"), StatementSource.FromAuthor(Disp(
                    Equal(App("WeightedTwoReplicaSum", V("B"), V("pi"), V("weight")),
                        App("Mul", Factor(V("K"), App("Restrict", V("B"), V("K"))),
                            App("WeightedOrthogonalLiftSum", V("B"), V("pi"), V("weight")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a linear marking pi from V into any finite binary space, "
                    + "take K to be its kernel. Let the weight of a pair depend arbitrarily on its "
                    + "two labels and take values in any commutative ring. The sum over V squared "
                    + "equals the unmarked factor for K times the weighted sum of the lift signs "
                    + "over ordered pairs of surviving labels. In a cycle space this applies to "
                    + "the polynomial obtained by retaining a separate variable on each marked edge."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => StrataLint.Scribe.FormulaDsl.Id(name);
    private static Formula App(string name, params Formula[] args) => Call(name, args);
    private static Formula Equal(Formula left, Formula right) => App("Eq", left, right);

    private static Formula Factor(Formula space, Formula pairing) =>
        App("Pow", App("Neg", Num(2)), App("Add", App("BinaryDimension", space),
            App("BinaryDimension", App("Radical", pairing))));
}
