using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Hurwitz;

internal sealed class NativeHurwitzMinimaxDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/SpinModels/auriclexa2026nativehurwitzhalfgap");

    private const string Module = "D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Native Hurwitz words and the exact error of a data-only half-fidelity gate.",
        H("Half fidelity under native Hurwitz words"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("native-hurwitz-minimax"),
                DeclarationHandle.Create(Module + "native_minimax"),
                H("Rational half fidelity is excluded and the least worst-case error is one quarter"),
                StatementSource.FromAuthor(Disp(Equal(Call("minimumWorstCaseError"),
                    new Formula.Fraction(Num(1), Num(4))))),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("Every data-only overlap quotient is rational, so its square differs from one half. The input 1 forces error at least 1/4 for every word. On every nonzero rational quaternion, one-sided multiplication by a half-real Hurwitz unit has fidelity 1/4 and hence attains that error."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-hurwitz-operators"),
                DeclarationHandle.Create(Module + "optimal_native_operators"),
                H("Exactly the one-sided half-real operators attain the optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("The representatives are the sixteen left multipliers and sixteen conjugate right multipliers by the signed Hurwitz units with scalar part ±1/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-hurwitz-twelfth"),
                DeclarationHandle.Create(Module + "native_word_twelfth"),
                H("The twelfth iterate of every native word is the identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("The two Hurwitz factors have orders dividing twelve. Their left and right actions commute."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-hurwitz-second"),
                DeclarationHandle.Create(Module + "native_word_second_nonorthogonal"),
                H("The second iterate has nonzero signed overlap on some rational input"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("If every second-iterate overlap vanished, polarization at the sum of one and its second image would force the fourth iterate to send one to minus one. Norm preservation and period twelve then give a contradiction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-hurwitz-length"),
                DeclarationHandle.Create(Module + "optimal_native_length_two"),
                H("Each of the 32 optimal signed operators takes two instructions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("The target rotor signs construct a two-instruction realization. Evaluation at one excludes the empty word. For a single instruction, unit cancellation and evaluation at one and the first imaginary axis exclude a one-sided action."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-hurwitz-noncentral"),
                DeclarationHandle.Create(Module + "noncentral_error_isLUB"),
                H("Two noncentral factors give supremal error one half"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For noncentral factors the real overlap interval contains zero. Rational quaternions are dense in the real quaternion space, so the fidelity approaches zero on rational inputs. Norm preservation bounds the error above by one half."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-hurwitz-classes"),
                DeclarationHandle.Create(Module + "projective_operator_iff"),
                H("Overall sign gives sixteen projective classes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("Two signed representatives have the same class exactly when their actions agree on every quaternion up to a single overall sign."))),
                DescribeRole.Theorem),
            Paragraph(Text("[Book source in English](https://books.trureturing.org/omega-unification/en/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-native-half-gap) · "
                + "[Book source in Chinese](https://books.trureturing.org/omega-unification/zh/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-native-half-gap) · "
                + "[Original derivation](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7407651273)")))));
}
