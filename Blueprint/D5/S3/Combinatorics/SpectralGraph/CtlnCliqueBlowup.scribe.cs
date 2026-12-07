using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CtlnCliqueBlowupDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/liu2026unbounded");

    public DocumentDefinition Create()
    {
        var i = F.Id("i");
        var n = F.Id("n");
        var m = F.Id("m");
        var sizes = F.Id("p");
        var positiveSizes = Seq(Open, Forall, Sp, i, Comma, Sp,
            new Formula.Subscript(sizes, i), Sp, Gt, Sp, D(0), Close);
        var positiveEpsilon = Seq(Varepsilon, Sp, Gt, Sp, D(0));
        var nonedge = F.Id("N");
        var fullNonedge = new Formula.Power(nonedge, Star);
        var identity = F.Id("I");
        var ones = Seq(Mathbf, Grp(D(1)));
        var diagonal = new Formula.Subscript(F.Id("D"), sizes);
        var sizeRow = new Formula.Power(sizes, F.Id("T"));
        var full = F.Id("A");
        var quotient = F.Id("Q");
        var lift = F.Id("L");
        var x = F.Id("x");
        var y = F.Id("y");
        var z = F.Id("z");
        var indeterminate = F.Id("X");
        var fullSolve = Equal(Multiply(full, x), ones);
        var quotientSolve = Equal(Multiply(quotient, y), ones);
        var lifted = Equal(x, Apply(lift, y));
        var nonedgeCoefficient = Add(DeltaLower, Varepsilon);
        var diagonalTerm = Multiply(Varepsilon, identity);
        var uniformCoefficient = Subtract(D(1), Varepsilon);
        var fullFormula = Add(Add(diagonalTerm, Multiply(uniformCoefficient, F.Id("J"))),
            Multiply(nonedgeCoefficient, fullNonedge));
        var quotientFormula = Add(Add(diagonalTerm, Multiply(uniformCoefficient, Multiply(ones, sizeRow))),
            Multiply(nonedgeCoefficient, Multiply(nonedge, diagonal)));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Graph, quotient, positivity, and stability of a weighted CTLN clique blow-up.",
            H("Weighted CTLN clique blow-ups"),
            Blocks(
                Paragraph(Text("Each class i of a finite class set has a natural size "),
                    Math(new Formula.Subscript(sizes, i)), Text(". Vertices are pairs consisting of a class and a vertex in that class. With rows as targets and columns as sources, the full non-edge matrix "),
                    Math(fullNonedge), Text(" copies "), Math(nonedge),
                    Text(" along both class indices. An arc joins distinct vertices when its target-source entry is zero. A binary class matrix with zero diagonal gives a bidirected clique inside each class. If every size is positive, any missing arc between distinct classes survives.")),
                Describe.Lean(DescribeId.Create("clique-blowup-cardinality"),
                    DeclarationHandle.Create(Owner + "card_vertex"), H("Vertex count"),
                    StatementSource.FromAuthor(Disp(Equal(n, Seq(new Formula.Subscript(Sum, i), Sp,
                        new Formula.Subscript(sizes, i))))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("The classes are disjoint. Zero-sized classes contribute zero to the sum."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("clique-blowup-matrix"),
                    DeclarationHandle.Create(Owner + "blowupMatrix"), H("Full matrix"),
                    StatementSource.FromAuthor(Disp(Equal(full, fullFormula))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("For a loopless graph, "), Math(Equal(full, Subtract(identity, F.Id("W")))),
                        Text(" is the CTLN matrix of Section 2, equation (3). Here J is the all-ones matrix and I is the identity in the relevant dimension. At input one, a strictly positive real solution of "),
                        Math(fullSolve), Text(" is a full-support fixed point. Its Jacobian is "), Math(new Formula.Negate(full)), Text("."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("clique-blowup-quotient"),
                    DeclarationHandle.Create(Owner + "quotientMatrix"), H("Class quotient"),
                    StatementSource.FromAuthor(Disp(Equal(quotient, quotientFormula))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("Equation (4) weights the source columns of the non-edge matrix by right multiplication with "),
                        Math(diagonal), Text(", the diagonal of class sizes. The matrix formulas make sense over a commutative ring for arbitrary parameters and class matrices."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("clique-blowup-intertwining"),
                    DeclarationHandle.Create(Owner + "blowupMatrix_mulVec_lift"), H("Action on class-constant vectors"),
                    StatementSource.FromAuthor(Disp(Equal(Multiply(full, Apply(lift, y)),
                        Apply(lift, Multiply(quotient, y))))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("The lift L gives each vertex the coordinate of its class. Each class sum of a lifted vector is the class size times its coordinate. The same action formula shows that A acts by epsilon on vectors whose sum in every class is zero."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("clique-blowup-solutions"),
                    DeclarationHandle.Create(Owner + "blowupMatrix_mulVec_one_iff"), H("Real solutions at uniform input"),
                    StatementSource.FromAuthor(Disp(Seq(
                        positiveSizes, Sp, Land, Sp, NotEqual(Varepsilon, D(0)), Sp, Longrightarrow, Sp,
                        Open, fullSolve, Sp, Iff, Sp, Exists, Sp, y, Comma, Sp,
                        Open, quotientSolve, Sp, Land, Sp, lifted, Close, Close))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("Assume every class size is positive and epsilon is nonzero. For each real vector x, subtracting two rows of the full equation in the same class gives epsilon times the difference of the corresponding entries. Thus every solution is class-constant. Taking one representative per class recovers the quotient equation."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("clique-blowup-positive-solutions"),
                    DeclarationHandle.Create(Owner + "exists_positive_solution_iff"), H("Strict positivity transfers"),
                    StatementSource.FromAuthor(Disp(Seq(
                        positiveSizes, Sp, Land, Sp, positiveEpsilon, Sp, Longrightarrow, Sp,
                        Open,
                        Open, Exists, Sp, x, Sp, Gt, Sp, D(0), Comma, Sp, fullSolve, Close, Sp, Iff, Sp,
                        Open, Exists, Sp, y, Sp, Gt, Sp, D(0), Comma, Sp, quotientSolve, Close,
                        Close))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("The existence equivalence is over real vectors with coordinatewise strict positivity, positive class sizes, and strictly positive epsilon. The lift preserves positivity and representatives recover it in the quotient."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("clique-blowup-stability"),
                    DeclarationHandle.Create(Owner + "positiveStable_blowupMatrix_iff"), H("Positive stability transfers"),
                    StatementSource.FromAuthor(Disp(Seq(
                        positiveSizes, Sp, Land, Sp, positiveEpsilon, Sp, Longrightarrow, Sp,
                        Open, Stable(full, z, identity), Sp, Iff, Sp, Stable(quotient, z, identity), Close))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(
                        Paragraph(Text("Both matrices are complex, with real parameters cast into the complex numbers. Assume positive class sizes and strictly positive epsilon. A quotient eigenvector lifts to a full eigenvector. Class averages send a full eigenvector to a quotient eigenvector whenever its average is nonzero. In the zero-average case the only possible eigenvalue is epsilon.")),
                        Paragraph(Text("Liu's Lemma 2.2 expresses the two invariant subspaces by the characteristic polynomial factorization "),
                            Math(Equal(Characteristic(full, indeterminate),
                                Multiply(new Formula.Power(Subtract(indeterminate, Varepsilon), Subtract(n, m)),
                                    Characteristic(quotient, indeterminate)))),
                            Text(", where m is the number of classes. The declaration states the determinant nonvanishing equivalence on the closed left half-plane."))),
                    DescribeRole.Theorem))));
    }

    private static Formula Characteristic(Formula matrix, Formula variable) =>
        Apply(new Formula.Subscript(F.Id("chi"), matrix), variable);

    private static Formula Stable(Formula matrix, Formula z, Formula identity) =>
        Seq(Open, Forall, Sp, z, Sp, InMacro, Sp, Mathbb, Grp(F.Id("C")), Comma, Sp,
            Re, Sp, z, Sp, Leq, Sp, D(0), Sp, Longrightarrow, Sp,
            NotEqual(Apply(Seq(Operatorname, Grp(F.Id("det"))), Subtract(Multiply(z, identity), matrix)), D(0)), Close);

    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
}
