using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum;

internal sealed class ClockGlobalContrastDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Observer/gieselsathe2026interactingclocks");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite-dimensional maximum squared contrast of a capped covariant clock at a prescribed period.",
        H("Sharp periodic clock contrast"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-global-trace-square"),
                DeclarationHandle.Create("D5/S3/Quantum/ClockGlobalContrast.isGreatest_trace_sq"),
                H("Attained global maximum at a prescribed positive period"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let ι index a finite-dimensional complex energy eigenbasis and let e(i) "
                        + "be the angular energy E(i)/ℏ with ℏ > 0. Fix T > 0. Write the effect seed as "
                        + "A = I + Q with Q Hermitian and impose the spectral cap 0 ≤ A ≤ 2I, or "
                        + "equivalently positive semidefiniteness of I + Q and I − Q. The covariant orbit "
                        + "is U(t) A U(t)† with U(t) diagonal and entries exp(−it e(i)). "
                        + "Require T to be a period of the effect orbit and its average with respect to "
                        + "dt/T over [0,T] to be I.")),
                    Paragraph(Text("Contrasts(e,T) is the set of real values Re Tr(Q²) over all these "
                        + "admissible Q. For Hermitian Q this is its squared Hilbert–Schmidt norm. "
                        + "For each distinct return phase z = exp(−iT e(i)), let N_z be the number "
                        + "of indices with that phase and M_z the largest multiplicity of an exact "
                        + "angular energy within that sector. The value optimalContrast(e,T) is the "
                        + "sum over z of 2 min(⌊N_z/2⌋, N_z − M_z). IsGreatest asserts both "
                        + "the bound for every admissible Q and attainment by an admissible Q.")),
                    Paragraph(Text("ClockPeriodReduction.periodic_normalized_iff reduces the orbit "
                        + "constraints to vanishing between distinct return phases and identity "
                        + "compression of A on each exact-energy eigenspace. Within each phase "
                        + "sector, SharpClockSector gives the bound and attains it by swaps on "
                        + "disjoint pairs of unequal energies. The direct sum is admissible and "
                        + "its squared contrast adds across sectors.")),
                    Paragraph(Text("Giesel–Sathe, Section IV.C, “Qubit clock coupled to a qubit system,” "
                        + "gives a dressed effect for the interacting two-qubit model and leaves "
                        + "the interacting periodic case for future work. The Lean theorem "
                        + "optimizes over all seeds satisfying the stated finite-dimensional constraints.")),
                    Paragraph(Text("In the separate analytic two-qubit example, take ℏ, ω > 0 and "
                        + "ζ = √((ℏω)² + α²). At β = ℏω − ζ and 0 < ζ − ℏω < ℏω/4, "
                        + "the level 2ℏω and the zero doublet share a return phase at T = 2π/ω. "
                        + "The other energy level has a different return phase. Pairing 2ℏω "
                        + "with one zero-energy vector gives an alternative seed with contrast "
                        + "two. On that zero-energy input, the Born clock density is uniform and "
                        + "the square-root conditioning rule of Eq. (14), followed by tracing out "
                        + "the clock, gives time-dependent system coherence. The contrast "
                        + "theorem concerns the effect seed. The coherence calculation uses the "
                        + "two-qubit subsystem split and the specified conditional update."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var index = F.Id("iota");
        var energy = F.Id("e");
        var period = F.Id("T");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var greatest = Call("IsGreatest", Call("Contrasts", energy, period),
            Call("optimalContrast", energy, period));
        var positivePeriod = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, period);
        return All("iota", F.Id("Type"), Seq(
            OpenBracket, Call("Fintype", index), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", index), CloseBracket, Sp,
            All("e", new Formula.TypeArrow(index, reals),
                All("T", reals, new Formula.Logic(positivePeriod, FormulaLogicOperator.Implies, greatest)))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
}
