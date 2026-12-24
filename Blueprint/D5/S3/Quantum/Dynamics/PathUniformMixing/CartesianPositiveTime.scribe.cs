using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class CartesianPositiveTimeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A dense common positive-time orbit realizes the two marginal means and every cross product exactly.",
        H("Product barycenters on a common positive-time orbit"),
        Blocks(
            Describe.Lean(DescribeId.Create("full-support-from-stretch"),
                DeclarationHandle.Create(Prefix + "exists_full_support_of_stretched_finite_law"),
                H("Full-support probability from a stretched law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On a compact topological space with its Borel measurable structure and measurable singletons, let a full-support probability measure give zero mean to a continuous finite-dimensional real moment map. Suppose a finite probability law gives mean λ times a target, with λ > 1. Mix the finite law with weight 1/λ and the zero-mean law with weight 1−1/λ. The result has the prescribed target mean and positive mass on every nonempty open set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cartesian-moment-coordinates"),
                DeclarationHandle.Create(Prefix + "coordinates"),
                H("Marginal and cross coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For coordinate sets I and J, concatenate the two marginal vectors and the I × J vector of all coordinate products."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("product-barycenter-positive-time-law"),
                DeclarationHandle.Create(Prefix + "product_barycenter_positive_time_law"),
                H("An exact law at finitely many common positive times"),
                StatementSource.FromAuthor(Disp(ProductBarycenter())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let X and Y be compact topological spaces, equipped with measurable structures that are Borel on X, Y and their product. The measures μ and ν are probabilities that give positive mass to every nonempty open set. The real-time map o has dense image from the strictly positive times. For continuous real coordinate maps f and g with finite coordinate sets I and J, C is the coordinates map on the disjoint union I ⊕ (J ⊕ (I × J)). Its first two blocks are the marginal vectors, and its third is the vector of their pointwise cross products.")),
                    Paragraph(Text("The exact law has at least one atom. Its times are injective and strictly positive, and its strictly positive weights sum to one. The vector identity gives both marginal means and all products of these means in the same order as C.")),
                    Paragraph(Text("Center the moment map at that barycenter. The full support of the product probability puts zero in the intrinsic interior of the closed convex hull. Density and invariance of intrinsic interior under convex closure put the barycenter in the convex hull of strictly positive-time values.")),
                    Paragraph(Text("An affinely independent positive convex representation uses at most |I|+|J|+|I||J|+1 = (|I|+1)(|J|+1) points. Choose a positive time for each point. Distinct moment points force distinct times."))),
                DescribeRole.Theorem))));

    private static Formula ProductBarycenter()
    {
        Formula x = F.Id("x"), y = F.Id("y"), spaceX = F.Id("X"), spaceY = F.Id("Y");
        Formula indexI = F.Id("I"), indexJ = F.Id("J"), i = F.Id("i"), j = F.Id("j");
        Formula f = F.Id("f"), g = F.Id("g"), o = F.Id("o"), t = F.Id("t"), w = F.Id("w");
        Formula k = F.Id("k"), atom = Call("Fin", k);
        Formula reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula productSpace = Seq(spaceX, Sp, Times, Sp, spaceY);
        Formula positiveImage = Seq(OpenBrace, Call("o", t), Sp, Mid, Sp,
            t, Sp, InMacro, Sp, reals, Comma, Sp, t, Sp, Gt, Sp, D(0), CloseBrace);
        Formula meanF = Seq(Overline, Grp(f)), meanG = Seq(Overline, Grp(g));
        Formula crossMeans = new Formula.Subscript(
            Seq(Open, At(meanF, i), Sp, At(meanG, j), Close),
            Seq(Open, i, Comma, j, Close, Sp, InMacro, Sp, indexI, Sp, Times, Sp, indexJ));
        Formula barycenter = Seq(Open, meanF, Comma, Sp, meanG, Comma, Sp, crossMeans, Close);
        Formula upper = Multiply(Add(Cardinality(indexI), D(1)), Add(Cardinality(indexJ), D(1)));
        Formula sum = At(Sum, Seq(Ell, Sp, InMacro, Sp, atom));
        Formula weight = At(w, Ell), time = At(t, Ell);

        return new Formula.Aligned([
            Seq(Call("Compact", spaceX), Sp, Land, Sp, Call("Compact", spaceY), Sp, Land, Sp,
                Call("Borel", spaceX), Sp, Land, Sp, Call("Borel", spaceY), Sp, Land, Sp, Call("Borel", productSpace)),
            Seq(Mu, Sp, InMacro, Sp, Call("Measure", spaceX), Comma, Quad, Sp, Nu, Sp, InMacro, Sp, Call("Measure", spaceY),
                Comma, Quad, Sp, Call("Probability", Mu), Sp, Land, Sp, Call("Probability", Nu)),
            Seq(Call("OpenPos", Mu), Sp, Land, Sp, Call("OpenPos", Nu), Comma, Quad, Sp,
                Call("Finite", indexI), Sp, Land, Sp, Call("Finite", indexJ)),
            Seq(o, Colon, Sp, reals, Sp, To, Sp, productSpace, Comma, Quad, Sp,
                Call("closure", positiveImage), Sp, Eq, Sp, productSpace),
            Seq(f, Colon, Sp, spaceX, Sp, To, Sp, new Formula.Power(reals, indexI), Comma, Quad, Sp,
                g, Colon, Sp, spaceY, Sp, To, Sp, new Formula.Power(reals, indexJ), Comma, Quad, Sp,
                Call("Continuous", f), Sp, Land, Sp, Call("Continuous", g)),
            Seq(meanF, Sp, Eq, Sp, Int, Sp, Call("f", x), Sp, F.Id("d"), Mu, Open, x, Close, Comma, Quad, Sp,
                meanG, Sp, Eq, Sp, Int, Sp, Call("g", y), Sp, F.Id("d"), Nu, Open, y, Close),
            Seq(Longrightarrow, Sp, Exists, Sp, k, Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
                Exists, Sp, t, Comma, Sp, w, Colon, Sp, atom, Sp, To, Sp, reals, Comma),
            Seq(Quad, Sp, D(1), Sp, Leq, Sp, k, Sp, Leq, Sp, upper, Sp, Land, Sp, Call("Injective", t)),
            Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, Ell, Sp, InMacro, Sp, atom, Comma, Sp,
                time, Sp, Gt, Sp, D(0), Sp, Land, Sp, weight, Sp, Gt, Sp, D(0), Close,
                Sp, Land, Sp, sum, Sp, weight, Sp, Eq, Sp, D(1)),
            Seq(Quad, Sp, Land, Sp, sum, Sp, weight, Sp, Cdot, Sp, Call("C", Call("o", time)),
                Sp, Eq, Sp, barycenter)]);
    }

    private static Formula At(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Cardinality(Formula domain) => new Formula.Absolute(domain);
}
