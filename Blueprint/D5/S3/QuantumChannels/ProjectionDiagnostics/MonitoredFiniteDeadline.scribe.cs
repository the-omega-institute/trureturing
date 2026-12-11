using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumChannels.ProjectionDiagnostics;

internal sealed class MonitoredFiniteDeadlineDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumChannels/ProjectionDiagnostics/";
    private const string Declaration = Owner + "MonitoredFiniteDeadline.survival_zero_iff_phased_cycle";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Certain return by a finite probe deadline forces a phased orthonormal cycle.",
        H("Certain monitored return by a fixed deadline"),
        Blocks(
            Paragraph(Text("Let U be a unitary on a finite-dimensional complex inner product space, "
                + "let v be a unit vector, and let N be any natural deadline. Write S(n) for the actual "
                + "monitored survival after n probes and d for the complex dimension of the forward "
                + "cyclic space spanned by v and its unitary iterates. Write O(d) for orthonormality "
                + "of the family of iterates with indices from zero through d minus one.")),
            Describe.Lean(DescribeId.Create("finite-deadline-rigidity"),
                DeclarationHandle.Create(Declaration),
                H("The phased cycle criterion and its survival law"),
                StatementSource.FromAuthor(Law()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/HilbertOperators/grunbaum2013recurrence")),
                Blocks(
                    Paragraph(Text("For a positive lag, the inner product of two monitored vectors "
                        + "before the simultaneous index shift minus the inner product after it equals the product of their return "
                        + "amplitudes, conjugating the first. Summing over all probes through N leaves "
                        + "zero because the initial vector is orthogonal to every positive-index survivor "
                        + "and the vector at N has vanished. Conservation supplies a nonzero amplitude. "
                        + "If the first and last nonzero amplitudes occurred at different indices, the "
                        + "lag between them would isolate their nonzero product in this zero sum.")),
                    Paragraph(Text("The unitary iterates agree with the monitored history before the "
                        + "single return. They are orthonormal by unitarity and orthogonality to the "
                        + "initial vector. The closing phase makes their span invariant. The span is "
                        + "therefore the forward cyclic space, even when the ambient space is larger. "
                        + "Conversely, the orthonormal segment leaves the unitary history unaltered "
                        + "until the phased return, when projection makes the survivor zero.")),
                    Paragraph(Text("The survival law and stepwise conservation give all first-return "
                        + "mass at d. Zero probes leave survival equal to one. A one-probe cycle is "
                        + "allowed, and the closing phase has modulus one.")),
                    Paragraph(Text("Grünbaum, Velázquez, Werner, and Werner characterize the same "
                        + "deterministic clock spectrally in section 5 after equation (55). The "
                        + "fixed-deadline criterion here follows directly from the vector history."))),
                DescribeRole.Theorem)),
        [DocumentEdge.NarrativeReference.ToDocument(GidRef.Create(Owner + "CyclicMonitoredContraction")),
         DocumentEdge.NarrativeReference.ToDocument(GidRef.Create(Owner + "MonitoredReturnConservation"))]));

    private static Formula Dim => F.Id("d");
    private static Formula Deadline => F.Id("N");
    private static Formula Probe => F.Id("n");
    private static Formula Phase => F.Id("z");
    private static Formula V => F.Id("v");
    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Survival(Formula n) => Call("S", n);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula If(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula AtAllProbes(Formula condition) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), Naturals, condition);

    private static Formula Law()
    {
        Formula extinction = Equal(Survival(Deadline), D(0));
        Formula closure = new Formula.Bind(FormulaQuantifier.Exists,
            FormulaIdentifier.Create("z"), Complexes,
            And(Equal(new Formula.Norm(Phase), D(1)),
                Equal(Seq(F.Id("U"), Caret, Grp(Dim), V), Seq(Phase, V))));
        Formula criterion = new Formula.Logic(extinction, FormulaLogicOperator.Iff,
            And(Seq(Dim, Le, Sp, Deadline), And(Call("O", Dim), closure)));
        Formula survival = AtAllProbes(And(
            If(Seq(Probe, Lt, Dim), Equal(Survival(Probe), D(1))),
            If(Seq(Dim, Le, Sp, Probe), Equal(Survival(Probe), D(0)))));
        return Disp(And(Seq(D(0), Lt, Dim), And(criterion, If(extinction, survival))));
    }
}
