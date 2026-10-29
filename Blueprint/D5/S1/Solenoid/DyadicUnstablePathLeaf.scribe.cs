using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Solenoid;

internal sealed class DyadicUnstablePathLeafDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Path leaves of the actual dyadic solenoid are exactly the pairs asymptotic under inverse doubling.",
        H("Dyadic Path Leaves and Unstable Dynamics"),
        Blocks(
            Paragraph(Text(
                "S2 is the existing additive DyadicSolenoid of coherent unit-circle roots, with 2 x(j+1)=x(j) and the inherited product subspace topology. "
                + "The existing realFlow j has j(t)(k)=t/2^k modulo one. The additive endomorphism sigma sends coordinate k to coordinate k+1. "
                + "Coherence gives both 2 sigma(x)=x and sigma(2x)=x coordinatewise, so sigma is the inverse of doubling D(x)=2x.")),
            Describe.Lean(
                DescribeId.Create("dyadic-unstable-path-leaf"),
                DeclarationHandle.Create("D5/S1/Solenoid/DyadicUnstablePathLeaf.dyadic_unstable_path_leaf"),
                H("The full two-point path and asymptotic relation"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("x"), Comma, Sp, F.Id("y"), Sp, InMacro, Sp, F.Id("S2"), Comma, Esc,
                    Operatorname, Grp(F.Id("Joined")), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close,
                    Sp, Iff, Sp, F.Id("sigma"), Caret, Grp(F.Id("n")), Open, F.Id("y"), Close,
                    Sp, Minus, Sp, F.Id("sigma"), Caret, Grp(F.Id("n")), Open, F.Id("x"), Close,
                    Sp, To, Sp, D(0)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For all x and y, without any additional regularity or reconstruction hypothesis, Joined x y is equivalent to convergence of sigma^n(y)-sigma^n(x) to zero as n tends to infinity. "
                        + "The iterates are function iterates of the actual coordinate shift. This is the unstable relation for doubling because the contracting direction uses D inverse. "
                        + "It is a statement in the existing solenoid topology, with no uniformity over coordinates required.")),
                    Paragraph(Text(
                        "For an arbitrary difference d=y-x whose shifted iterates converge to zero, evaluation at coordinate zero gives d(n) tending to zero in the unit additive circle. "
                        + "Choose its centered representative b(n) in [-1/2,1/2). The circle norm equals its absolute value, so eventually every absolute value is less than 1/4. "
                        + "Coherence makes 2 b(n+1)-b(n) an integer. Its absolute value is less than 3/4, forcing that integer to vanish. "
                        + "Consequently b(N+k)=b(N)/2^k, including k=0, and t=2^N b(N) reconstructs every tail coordinate as j(t)(N+k).")),
                    Paragraph(Text(
                        "Every head coordinate is recovered using the original coordinates lemma from DyadicTimeSeparation: d(j)=2^N d(j+N). "
                        + "Apply the tail identity at N+j=j+N and the same compatibility identity to j(t). This reconstructs all coordinates without any smallness hypothesis on the finite head. "
                        + "Thus an arbitrary convergent coherent root sequence lies on one real-flow orbit; the proof does not start by assuming that form.")),
                    Paragraph(Text(
                        "Conversely, the existing path classification gives y-x=j(t) for joined points. Additivity transports subtraction through every iterate, and the coordinate identity gives sigma^n(j(t))=j(t/2^n). "
                        + "Continuity of the existing realFlow and geometric decay imply convergence to zero. Reconstruction in the other direction supplies a real-flow translate, and the continuous image of a real path supplies Joined. "
                        + "The path classification and continuity are reused; the new inferential step is integer-carry rigidity for an arbitrary root tail.")),
                    Paragraph(Text(
                        "This is the classical relationship between real-flow leaves, path components and unstable sets in dyadic solenoid theory. No priority or literature novelty is claimed. "
                        + "The theorem concerns the declared inverse-limit group and topology; it does not assert smoothness, an intrinsic leaf topology, entropy, or a physical realization."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Solenoid/DyadicPathComponent")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Solenoid/DyadicTimeSeparation")),
        ]));
}
