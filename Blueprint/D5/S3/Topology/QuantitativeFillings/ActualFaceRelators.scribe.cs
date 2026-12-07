using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuantitativeFillings;

internal sealed class ActualFaceRelatorsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/QuantitativeFillings/ActualFaceRelators.";
    private static AssessedProvenance Source => AssessedProvenance.FromRepo(
        LibraryNoteRef.Create("D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every finite native counted deformation gives a signed actual-face relator list of exactly its charged triangle count, simultaneously for all compatible coefficients.",
        H("Exact signed relators of actual face paths"),
        Blocks(
            Describe.Lean(DescribeId.Create("actual-triangle"),
                DeclarationHandle.Create(Owner + "ActualTriangle"),
                H("Actual ordered triangles"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("An actual ordered triangle consists of three actual vertices a, b, c, proofs that they are pairwise distinct, and a proof that their three-vertex set is a face of K. The one-skeleton alone does not supply this last proof: an unfilled three-clique is excluded."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("free-edge-word"),
                DeclarationHandle.Create(Owner + "word"),
                H("The free word of a native path"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("Let V be any linearly ordered type and K any pre-abstract simplicial complex on V. The generators E are the increasing pairs of distinct actual vertices spanning an actual edge; the original Generator for the one-skeleton and the bottom graph imposes no further restriction because bottom has no adjacency. The group F is FreeGroup(E). The original freeGain assigns the positive generator to an increasing edge, its inverse to the reversed edge, and one to a stutter. W(P) is Mathlib's forward endpoint-weight product. Concatenation multiplies words in path order, and the nil path has word one."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("signed-occurrence"),
                DeclarationHandle.Create(Owner + "Occurrence"),
                H("Signed occurrences retain actual faces"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("Each list entry stores a conjugator c in F, an actual ordered triangle tau, and a Boolean sign. The sign false denotes exponent +1 and true denotes exponent -1. Its boundary is R(tau)=g(a,b) g(b,c) g(c,a), using the universal edge gain. The factor is c R(tau) to that sign c inverse. List order, repeated faces, and both signs are retained as data."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("signed-actual-face-factorization"),
                DeclarationHandle.Create(Owner + "signed_actual_face_factorization"),
                H("An exact coefficient-independent relator certificate"), StatementSource.WithoutFormula(), Source,
                Blocks(
                    Paragraph(Text("For every pair of actual vertices x,y, every two native face paths P,Q from x to y, every natural n, and every native Deformation P Q n, there exists a single ordered list L of signed occurrences with length exactly n whose factor product equals W(P) W(Q) inverse in F. After this L has been chosen, for every group H and endpoint labeling g with g(a,a)=1 and g(b,a)=g(a,b) inverse on every nondegenerate actual edge, the same L evaluates to the forward g-product of P times the inverse forward g-product of Q. Conjugators are evaluated by FreeGroup.lift on the increasing actual edges. No triangle-flatness or commutativity assumption is imposed on g.")),
                    Paragraph(Text("Induction on the native deformation constructs the list. Reflexivity, stutters and backtracks use the empty list. An actual triangle replacement contributes one positive occurrence. Reversing a deformation reverses list order and flips every sign; composing deformations appends their lists. Placing a deformation between fixed left and right paths left-multiplies each conjugator by the word of the left context; the right context cancels in the comparison word. FreeGroup.lift transports this same free identity to every compatible labeling, preserving multiplication, inverses, and list products.")),
                    Paragraph(Text("The theorem includes n=0, nil paths, stutters, backtracks, repeated triangle uses, both directions of every move, and arbitrary finite path contexts and transitive composites. K may be infinite or disconnected; it need not be flag or chordal. There is no intermediate-path-length bound. The proposition Deformation supplies existence of such a list and does not store a canonical face histogram. An exact total count gives no sampling-law congestion estimate or global potential.")),
                    Paragraph(Text("The cited paper supplies the background of counted triangular fillings. The exact free-group statement here is a derivation from the native counted relation, with explicit ordered actual-face occurrences and universal coefficients; it is not attributed as a literal statement of the paper.")),
                    Paragraph(Text("For a filled triangle, assign the increasing edges two noncommuting permutations and one identity permutation, and give each reverse edge its inverse and each diagonal the identity. The theorem applies to its two-edge path and direct edge using one common free certificate, then evaluates that certificate under either this labeling or any other compatible labeling. The empty certificate for a nil path remains valid under the same labelings. A three-clique without its two-simplex cannot supply an actual-triangle entry."))),
                DescribeRole.Theorem))));
}
