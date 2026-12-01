using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class DyadicEchoDimensionsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two integer paths start at v=c u, where c is nonzero and the primitive direction u admits an integer Bézout vector h with h·u=1. At each gate the common control C obeys CᵀC=2ᵏI. The paths update by D↦CD and E↦A²CE+B²JCE, with an arbitrary integer matrix J. Take integers A and B with gcd(A,B)=1, and write B=2ʳm with odd integer m and natural exponents r and k, let d be the dimension, and write L(w) for the full terminal dot product after a finite gate word w. Put s(d)=0 through dimension three and s(d)=1 otherwise.",
        H("Which denominator powers permit a zero integer echo?"),
        Blocks(Describe.Lean(DescribeId.Create("echo-dimension-criterion"),
            DeclarationHandle.Create("D5/S3/Quantum/Dynamics/DyadicEchoDimensions.zero_overlap_dimension_iff"),
            H("The odd squared divisor and two dimension thresholds"),
            StatementSource.FromAuthor(Disp(Seq(Open, Exists, Sp, F.Id("w"), Comma, Sp,
                F.Id("L"), Open, F.Id("w"), Close, Eq, D(0), Close, Sp, Iff, Sp,
                F.Id("m"), Caret, Grp(D(2)), Sp, Mid, Sp, Open, F.Id("u"), Sp, Cdot, Sp,
                F.Id("u"), Close, Sp, Land, Sp, Open, D(5), Sp, Le, Sp, F.Id("d"), Sp, Lor, Sp,
                F.Id("r"), Sp, Le, Sp, F.Id("s"), Open, F.Id("d"), Close, Close))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("The odd part m² must divide u·u in every dimension. In dimensions one through three B must be odd. In dimension four it may also have exactly one factor of two. In dimensions five and above any exponent r is possible. The criterion includes vanishing terminal vectors and uses the full class of allowed integer controls and returns.")),
                Paragraph(Text("For the low-dimensional obstruction, track the exact power of two dividing each of D·D, E·E, and D·E. Initially all three orders agree. A common control raises all three by k. Integer squares are 0, 1, or 4 modulo 8: for a vector with at least one odd coordinate, its squared norm is never divisible by 4 through dimension three, and never divisible by 8 in dimension four. Applied after removing common factors of two, this bounds every integer bilinear error term. An even B in the first three dimensions, or a multiple of 4 in dimension four, makes every return perturbation divisible by one more power of two than the tracked value. The terminal overlap retains finite order.")),
                Paragraph(Text("For the additional four-dimensional case B=2m, the identity, two pairings of planar Hadamard blocks, and a four-coordinate Hadamard furnish four explicit controls. For any nonzero parity mask one of them maps every output coordinate to an odd integer. The resulting primitive norm is divisible by 4, and its odd divisibility is preserved. The integer rank-one Bézout return then cancels the full overlap.")),
                Paragraph(Text("In dimension at least five choose five positions including an odd entry. On those positions take the vector t=(±1,1,1,1,2), with the sign at that odd entry. The two possible dot products with the current primitive vector differ by twice an odd number, so one is indivisible by 4. The control 4I−ttᵀ has Gram matrix 16I. Dividing the output by its common factor 1 or 2 produces another primitive direction whose squared norm is respectively 16 or 4 times the previous norm. After at most r repetitions the full B² divides that norm. The product of the preparatory controls is itself an allowed control. After multiplying these controls in execution order, use the Bézout return in that same gate.")),
                Paragraph(Text("For A=1 and B=2 in four dimensions, start at (1,1,1,1). A gate with C=I and J=diag(−1,0,0,0) gives E=(−3,1,1,1) and leaves D at the seed. The initial dot product is 4 and the final one is 0. The general derivation and the four-dimensional argument are recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7312170252 and https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7312115953."))),
            DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("single-gate-criterion"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/DyadicEchoDimensions.one_gate_dimension_iff"),
                H("A single gate has the same reach as finite words"),
                StatementSource.FromAuthor(Disp(Seq(Open, Exists, Sp, F.Id("g"), Comma, Sp,
                F.Id("L"), Open, OpenBracket, F.Id("g"), CloseBracket, Close, Eq, D(0), Close, Sp, Iff, Sp,
                F.Id("m"), Caret, Grp(D(2)), Sp, Mid, Sp, Open, F.Id("u"), Sp, Cdot, Sp,
                F.Id("u"), Close, Sp, Land, Sp, Open, D(5), Sp, Le, Sp, F.Id("d"), Sp, Lor, Sp,
                F.Id("r"), Sp, Le, Sp, F.Id("s"), Open, F.Id("d"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Exactly the same divisibility and dimension conditions characterize zero with a singleton word [g]. For necessity, use the finite-word result on [g]. For sufficiency, choose a product P of preparatory controls sending u to an integer multiple of a primitive direction x with x·x=B²t. Gram exponents add under multiplication. Set the return matrix of this one gate to −A²t hhᵀ with h·x=1. The second contribution cancels A²(x·x), including when A=0 or no preliminary control is needed."))),
                DescribeRole.Theorem))));
}
