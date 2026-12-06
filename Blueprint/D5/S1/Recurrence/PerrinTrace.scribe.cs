using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence;

internal sealed class PerrinTraceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/PerrinTrace.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/bagayokodemefaye2026perrinpadovan");
    private static readonly LibraryNoteRef Multiplicities =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/bravobravoluca2022multiplicities");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed Perrin sequence extends the three seeded terms and vanishes only at index one.",
        H("The signed Perrin sequence"),
        Blocks(
            Describe.Lean(DescribeId.Create("perrin-natural"), DeclarationHandle.Create(Prefix + "perrin"),
                H("Perrin numbers at natural indices"), StatementSource.FromAuthor(NaturalSequence()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The integer-valued sequence begins with R₀ = 3, R₁ = 0 and R₂ = 2. "
                    + "The equation Rₙ₊₃ = Rₙ₊₁ + Rₙ defines each later term. "
                    + "These are the indices and values used in Section 1 of Bagayoko, Deme and Faye."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("perrin-signed"), DeclarationHandle.Create(Prefix + "signedPerrin"),
                H("Perrin numbers at integer indices"), StatementSource.FromAuthor(SignedSequence()),
                AssessedProvenance.FromRepo(Source, Multiplicities),
                Blocks(Paragraph(Text(
                    "Use the trace of Qʲ, where Q sends the column (x,y,z) to (y,z,x+y). "
                    + "Its inverse sends (x,y,z) to (z−x,x,y), so the trace is integral "
                    + "at every signed index j."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("perrin-signed-seeds"),
                DeclarationHandle.Create(Prefix + "signedPerrin_seeds"),
                H("Initial traces"), StatementSource.FromAuthor(Seeds()), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The traces of the identity, Q and Q² are 3, 0 and 2 respectively."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("perrin-signed-recurrence"),
                DeclarationHandle.Create(Prefix + "signedPerrin_recurrence"),
                H("The recurrence at signed indices"), StatementSource.FromAuthor(Recurrence()),
                AssessedProvenance.FromRepo(Multiplicities),
                Blocks(Paragraph(Text(
                    "Writing S for the signed trace, the companion identity Q³ = Q + I gives the recurrence after "
                    + "multiplication by Qʲ and application of the trace. Its invertibility "
                    + "allows the same argument for negative j."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("perrin-natural-agreement"),
                DeclarationHandle.Create(Prefix + "signedPerrin_nat"),
                H("Agreement at natural indices"), StatementSource.FromAuthor(Agreement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The natural-index recurrence and the restriction of the trace satisfy "
                    + "the same order-three equation with coefficient vector (1,1,0) in "
                    + "ascending index order. Uniqueness from the three seeds gives agreement."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("perrin-signed-zero"),
                DeclarationHandle.Create(Prefix + "signedPerrin_eq_zero_iff"),
                H("The unique signed zero"), StatementSource.FromAuthor(Zeros()),
                AssessedProvenance.FromLiterature(Multiplicities),
                Blocks(
                    Paragraph(Text(
                        "Bravo, Bravo and Luca give the signed zero classification in Corollary 3 "
                        + "of On the Multiplicities of Padovan-Type Sequences. The matrix proof "
                        + "uses Q²⁸ = I + 8C, which makes the trace periodic modulo 8. "
                        + "Among the 28 residue representatives only index 1 gives a zero trace "
                        + "modulo 8. An exact zero therefore has the form j = 1 + 28t.")),
                    Paragraph(Text(
                        "For nonzero t, write t = 2ˢu with signed odd u. Inductive squaring "
                        + "gives Q raised to 28·2ˢ congruent to I + 2ˢ⁺³ C modulo 2ˢ⁺⁴. "
                        + "That matrix has square I modulo the same modulus, so raising it to "
                        + "any signed odd power preserves it. Multiplying by Q gives trace "
                        + "435·2ˢ⁺³ modulo 2ˢ⁺⁴ because tr(QC) = 435. This is nonzero "
                        + "and agrees with the index-one specialization of the valuation "
                        + "congruence of Bravo and Irmak, Lemma 3.6. The seed R₁ = 0 gives "
                        + "the converse.")),
                    Paragraph(Text("The valuation specialization is recorded in "),
                        Ref("D5/L/RecurrenceAlgebraic/bravoirmak2024valuations"), Text("."))),
                DescribeRole.Theorem))));

    private static Formula N => F.Seq(F.Mathbb, F.Grp(F.Id("N")));
    private static Formula Z => F.Seq(F.Mathbb, F.Grp(F.Id("Z")));

    private static Formula At(Formula index) => new Formula.Subscript(F.Id("R"), index);

    private static Formula SignedAt(Formula index) => new Formula.Subscript(F.Id("S"), index);

    private static Formula Domain(string name, Formula domain) =>
        F.Seq(F.Id(name), F.Colon, F.Sp, domain, F.Sp, F.To, F.Sp, Z);

    private static Formula Each(string binder, Formula domain, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(binder), domain)], body);

    private static Formula Step(Func<Formula, Formula> sequence, Formula index) =>
        Equal(sequence(Add(index, Num(3))), Add(sequence(Add(index, Num(1))), sequence(index)));

    private static Formula NaturalSequence() => F.Disp(new Formula.Aligned([
        Domain("R", N),
        Equal(At(Num(0)), Num(3)),
        Equal(At(Num(1)), Num(0)),
        Equal(At(Num(2)), Num(2)),
        Each("n", N, Step(At, F.Id("n"))),
    ]));

    private static Formula SignedSequence() => F.Disp(new Formula.Aligned([
        Domain("S", Z),
        Each("j", Z, Equal(SignedAt(F.Id("j")), Call("tr", new Formula.Power(F.Id("Q"), F.Id("j"))))),
    ]));

    private static Formula Seeds() => F.Disp(new Formula.Aligned([
        Equal(SignedAt(Num(0)), Num(3)),
        Equal(SignedAt(Num(1)), Num(0)),
        Equal(SignedAt(Num(2)), Num(2)),
    ]));

    private static Formula Recurrence() => F.Disp(Each("j", Z, Step(SignedAt, F.Id("j"))));

    private static Formula Agreement() =>
        F.Disp(Each("n", N, Equal(SignedAt(F.Id("n")), At(F.Id("n")))));

    private static Formula Zeros() => F.Disp(Each("j", Z,
        new Formula.Logic(Equal(SignedAt(F.Id("j")), Num(0)), FormulaLogicOperator.Iff,
            Equal(F.Id("j"), Num(1)))));
}
