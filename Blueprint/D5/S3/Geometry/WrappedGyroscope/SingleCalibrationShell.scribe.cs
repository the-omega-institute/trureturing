using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.WrappedGyroscope;

internal sealed class SingleCalibrationShellDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/WrappedGyroscope/SingleCalibrationShell.";
    private static Formula V(string symbol) => F.Id(symbol);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can one rational-shell phase reading be exact and still have an unstable inverse everywhere?",
        H("A mirror limit on each rational phase shell"),
        Blocks(
            Paragraph(Text("Fix a positive rational N and a rational spin (a,b) with a²+b²=N. Its normalized fourth phase is (X,Y), obtained by dividing the real and imaginary parts of (a+ib)⁴ by N². Its direction records the original spin angle modulo π/2. The calibrated scalar measurement gives Y. Write E for the subset of the real line consisting of the values of Y attained on this same shell. The topology on E is the usual real subspace topology. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7323116393")),
            Paragraph(Text("For the chosen input (a,b), let L assert the existence of a sequence of rational pairs (Aₖ,Bₖ) with Aₖ²+Bₖ²=N for every k, whose measured components tend to Y and whose horizontal components tend to −X.")),
            Describe.Lean(DescribeId.Create("reflected-limit"),DeclarationHandle.Create(Prefix+"mirror_sequence"),
                H("Shell points approaching the reflected phase"),
                StatementSource.FromAuthor(Disp(Seq(V("X"),Sp,Neq,Sp,Num(0),Sp,Land,Sp,V("L")))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Choose rational half-angle tangents tending to √2−1. Their rational Cayley rotations approach (1/√2,1/√2). Multiplying each rotation by a−ib produces the required shell sequence. Its limiting fourth power is the negative conjugate of the original fourth power. Thus its separation in the horizontal coordinate tends to 2|X|.")),
                    Paragraph(Text("If two fourth phases in this shell were reflections of one another, the product of the original two spins divided by N would be a rational unit spin whose fourth power is −1. Its coordinates would have equal squares summing to one, contradicting irrationality of √2. This also proves X is nonzero by taking both spins equal."))),DescribeRole.Theorem),
            Paragraph(Text("For each positive rational N, let D mean that a function on the real line maps every attained reading Y to its corresponding X. Let U mean that for every such function and every Y in E, the function is discontinuous at Y relative to E. If N has an empty rational shell, any function satisfies the decoding condition, and the assertion about points of E holds vacuously.")),
            Describe.Lean(DescribeId.Create("discontinuous-inverse"),DeclarationHandle.Create(Prefix+"inverse_discontinuous"),
                H("Every exact decoder is discontinuous at each attained reading"),
                StatementSource.FromAuthor(Disp(Seq(V("D"),Sp,Land,Sp,V("U")))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("Two phases on the unit circle with the same Y can differ only in the sign of X. Exclusion of the reflected phase gives uniqueness on E. Choosing one representative at each attained value defines an exact decoder.")),
                    Paragraph(Text("On the sequence in the first theorem, continuity would force the decoded horizontal coordinates to tend to X. They tend to −X, and X is nonzero. Values assigned outside E play no role. The fourth-phase vector is recovered by pairing the decoded X with the measured Y."))),DescribeRole.Theorem))));
}
