using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.SubdirectProducts;

internal sealed class OddDiagonalCubeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Odd diagonal witnesses in a simple cube", H("Odd diagonal witnesses in a simple cube"),
        Blocks(
            Paragraph(Text("Let S be a nonabelian simple group, and let T be a subgroup of " +
                "S cubed whose three coordinate projections are onto. Finiteness is unnecessary. " +
                "Coordinates are written as (x,y,z), with the right-associated Lean product " +
                "S times (S times S).")),
            Describe.Lean(
                DescribeId.Create("simple-cube-singleton-or-automorphic-diagonal"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubdirectProducts/OddDiagonalCube.singleton_or_automorphic_diagonal"),
                H("A singleton or an automorphic diagonal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every chosen a in S, T contains (a,1,1), (1,a,1), " +
                    "or (1,1,a), or there are automorphisms e2 and e3 of S such that " +
                    "(a,e2(a),e3(a)) belongs to T. The automorphisms are explicit witnesses " +
                    "in the theorem's conclusion, preserving any automorphism-invariant readout " +
                    "exactly at the three supported coordinates.")),
                    Paragraph(Text("For a pair image, Mathlib's canonical Goursat kernels are " +
                    "normal. Simplicity makes each trivial or the whole factor. A whole kernel " +
                    "makes the pair projection onto; two trivial kernels give the graph of an " +
                    "automorphism via Mathlib's exists_mulEquiv_eq_graph. For an onto pair, the " +
                    "third-coordinate image of the intersection of its two projection kernels " +
                    "is normal in S. If it is the whole group, it supplies a prescribed " +
                    "singleton. If trivial, the third coordinate descends to the full pair. " +
                    "NikolovSegal.subdirect_simple_factorization makes this descended surjection " +
                    "factor through one coordinate. Prescribing the identity in that coordinate " +
                    "and a in the other gives a singleton. If neither the first-second nor " +
                    "first-third pair is onto, their two graph automorphisms yield the diagonal " +
                    "by lifting a under the first projection."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-cube-singleton-or-all-mem"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubdirectProducts/OddDiagonalCube.singleton_or_all_mem"),
                H("A prescribed invariant subset"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let A be a subset preserved by every automorphism of S " +
                    "and choose a in A. Then T contains one of the three prescribed singletons " +
                    "with value a, or a tuple with all three coordinates in A. Apply the " +
                    "automorphism witnesses of the structural dichotomy to a. The identity " +
                    "need not belong to A. This consequence is consumed by the readout theorem " +
                    "with the exact fiber A consisting of the elements x for which f(x)=f(a)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simple-cube-invariant-nonzero-sum"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubdirectProducts/OddDiagonalCube.exists_nonzero_sum"),
                H("An invariant readout detects a tuple"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let C be any additive group and f map S to C. Suppose " +
                    "f(e(x))=f(x) for every automorphism e, f(1)=0, f(a) is nonzero, and " +
                    "three times f(a) is nonzero. Some tuple (x,y,z) in T then satisfies " +
                    "f(x)+f(y)+f(z) nonzero. Apply the subset theorem to the exact fiber of " +
                    "f(a). A singleton gives exactly f(a), while the three-coordinate witness " +
                    "gives exactly three times f(a). Additive commutativity is unnecessary. " +
                    "Taking C to be ZMod 4 or ZMod 8 needs no change to the theorem. Merely " +
                    "knowing that each of three values is nonzero would not imply this conclusion; " +
                    "the equality of all three values with f(a) is the required bridge."))),
                DescribeRole.Theorem))));
}
