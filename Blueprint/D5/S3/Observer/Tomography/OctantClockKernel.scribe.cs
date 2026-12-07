using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Tomography;

internal sealed class OctantClockKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Tomography/OctantClockKernel.";

    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula All(string name, string domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), Id(domain), body);

    private static Formula Statement()
    {
        Formula c = Id("c"), s = Id("s"), zero = Num(0);
        Formula dark = Call("octantDark", c, s), diagonal = Call("traceFreeDiagonal", c);
        Formula x = Equal(Call("rate", c, s, zero, zero), zero);
        Formula y = Equal(Call("rate", c, zero, s, zero), zero);
        Formula allZero = And(diagonal, And(Equal(Call("xx", c), zero),
            And(Equal(Call("yy", c), zero), Equal(Call("zz", c), zero))));
        Formula conclusion = And(Iff(dark, diagonal), Iff(And(dark, And(x,y)), allZero));
        return All("c", "Coefficients", All("s", "Reals", new Formula.Logic(
            new Formula.Relation(s, FormulaRelationOperator.NotEqual, zero),
            FormulaLogicOperator.Implies, conclusion)));
    }

    private static DocumentBlock.Describe Definition(string name, string id, string title, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(body))),
            DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sampling a quadratic clock at rest and at the eight corners of a cube determines its drift, spatial trace and mixed coefficients. Two axis samples complete the calibration.",
        H("What eight octant clocks determine"), Blocks(
            Definition("Coefficients", "coefficients", "Differences in laboratory coordinates",
                "Use ten real coefficients. One gives the difference at rest, three form the linear drift, and six determine a symmetric three-dimensional spatial form."),
            Definition("rate", "readout", "The squared-rate difference",
                "At velocity v the reading is the rest difference plus twice the inner product of drift and v, minus the spatial quadratic form on v. Each off-diagonal entry contributes twice the product of the corresponding coordinates."),
            Definition("octantDark", "corners", "Rest and the eight signed velocities",
                "This predicate requires zero difference at rest and at every triple whose coordinates independently take either s or its negative."),
            Definition("traceFreeDiagonal", "trace-free", "The invisible diagonal changes",
                "The rest, drift and all mixed entries vanish. The three diagonal entries sum to zero."),
            Describe.Lean(DescribeId.Create("kernel"), DeclarationHandle.Create(Prefix + "octant_clock_kernel_and_two_axis_recovery"),
                H("The kernel and its recovery by two coordinate probes"), StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For any nonzero s, agreement at rest and all eight corners is equivalent to a traceless spatial diagonal difference. Adding the two coordinate probes at (s,0,0) and (0,s,0) forces every coefficient difference to vanish. The algebra holds for real coefficients regardless of signature. Applying it to squared proper-time readings requires a common coordinate system and timelike observations.")),
                    Paragraph(Text("Read the constant term at rest. Weight the eight corner differences by the sign of a chosen coordinate and sum to isolate that drift component. Weight by a product of two signs to isolate the corresponding mixed entry. The unweighted sum gives the spatial trace once the constant term is known. Conversely, changing the diagonal by a triple of sum zero changes no corner reading because the three squared coordinates agree there.")),
                    Paragraph(Text("Along the first coordinate axis the remaining reading difference is minus the first diagonal change times the square of s. The second axis determines the second diagonal change in the same way. Their sum determines the third through the trace condition."))),
                DescribeRole.Theorem))));
}
